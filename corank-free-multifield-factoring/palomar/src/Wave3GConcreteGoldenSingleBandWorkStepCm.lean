/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenSingleBandWorkBaseCm
public import Wave3GConcreteGoldenNarrowPlanBridgeCm
public import NarrowPaidGroupRateCm
public import NarrowOddReentryCostCm
public import BitTapeChronoRate
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteGoldenNarrowPlanBridgeCm
import all BitTapeChronoRate
public import NarrowHistoryCapsMountCm
import all NarrowHistoryCapsMountCm
public import NarrowHistoryWidthMountCm
import all NarrowHistoryWidthMountCm
public import NarrowOrdinalPlanMountCm
import all NarrowOrdinalPlanMountCm
public import NarrowCarrierRankWalkCm
import all NarrowCarrierRankWalkCm
public import NarrowShellWindowQueueCm
import all NarrowShellWindowQueueCm
public import NarrowFieldPacketRequestsCm
import all NarrowFieldPacketRequestsCm
public import NarrowBandShellsCm
import all NarrowBandShellsCm
public import NarrowHistoryShellMountCm
import all NarrowHistoryShellMountCm
public import NarrowOddOrdinarySupplyCm
import all NarrowOddOrdinarySupplyCm
public import NarrowOddTargetDenseSupplyCm
import all NarrowOddTargetDenseSupplyCm
import all NarrowHistoryBandWireMountCm
import all NarrowCensusStartCm
import all CompactSourceTemplateCm
import all NarrowCensusCapsWireCm
import all NarrowOddHitSelectCm
import all BandShellRequestsCm

public section

/-! Exact closed-form bounded `.Exec` replays for every sub-block inside a single Odd-Narrow
band (`NarrowHistoryWidthMountCm`, `NarrowOrdinalPlanMountCm`, `NarrowShellWindowQueueCm`,
`NarrowBandShellsCm`, `NarrowHistoryProducerCm`, `NarrowOddOrdinarySupplyCm`,
`NarrowOddTargetDenseSupplyCm`, and `NarrowOddTargetCommitQueueCm.Trace`), feeding
`Wave3GConcreteGoldenSingleBandWorkCm` without modifying any existing `.lean` files. -/

noncomputable section
namespace Wave3GConcreteGoldenSingleBandWorkStepCm

open Filter BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open FairStoppedSuffix (Reader)
open BitTape.TreeIO (tape width word)
open ExpandedRadixRecoveryCm (injection)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open AcceptedFieldArchiveCm (accepted)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open BandShellRequestsCm (Request labels)
open BandArchiveRationalParityCm (Archive)
open PrivateCompletionMaskCm (Certificate)
open CorrectedPrivateSurveyCm (Public)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open CorrectedRuntimeBandQueueCm (Job)
open CompactSourceTemplateCm (Window entry)
open CappedPrivateDescendantDemandCm (Record)
open NarrowFieldPacketRequestsCm (Kind)
open NarrowAddressRunsCm (joined)
open NarrowOrderedGroupReaderCm (Plan)
open NarrowGroupedStripTranscriptCm (scheduledCap)
open NarrowReadyGroupedPlanCm (span parent)
open Wave3GConcreteGoldenOddNarrowLossCm (sourceWindowsReader)
open NarrowOddHistoryCallbackCm (shiftedBook shiftBookFee)
open Wave3GConcreteGoldenSingleBandWorkBaseCm
open Wave3GConcreteGoldenNarrowPlanBridgeCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 180000

local instance : DecidableEq NarrowHistoryShellMountCm.Tape := Classical.decEq _
local instance : DecidableEq NarrowBandShellsCm.Tape := Classical.decEq _
local instance : DecidableEq NarrowShellWindowQueueCm.Tape := Classical.decEq _
local instance : DecidableEq NarrowOrdinalPlanMountCm.Tape := Classical.decEq _

/-! ### Section 1. Bounded `NarrowHistoryWidthMountCm` (`widthMountCap`) -/

@[expose] def widthMountCap (N headerW : ℕ) : ℕ :=
  let wN := NarrowHistoryWidthMountCm.width N
  (((residentProjFeeCap [true, true, true, false] headerW (width (num N)) + 1 + 1) + 1 +
    TreeIO.cubic NarrowHistoryWidthMountCm.program
      (40 * width (num N) + 40 * width (num wN) + NarrowHistoryWidthMountCm.visits N + 40)) + 1 +
    (4 * width (num wN) + 7))

theorem widthMountCap_mono (N : ℕ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    widthMountCap N h₁ ≤ widthMountCap N h₂ := by
  unfold widthMountCap
  dsimp only
  have h1 := residentProjFeeCap_mono [true, true, true, false] hh (le_refl (width (num N)))
  omega

theorem widthMountCap_rate {X : ℕ → Type} {headerW : Cost X} (hHdr : Rate 0 headerW) :
    Rate 0 (fun N x => widthMountCap N (headerW N x)) := by
  let c := Rate.c (X := X)
  have hN : Rate (X := X) 0 (fun N _ => width (num N)) :=
    ((c 4).left Rate.bits).add (c 4) |>.mono (Eventually.of_forall fun N _ => by
      have := BitTape.Genus.width_num N; omega)
  have hWN : Rate (X := X) 0 (fun N _ => width (num (NarrowHistoryWidthMountCm.width N))) := by
    have hSz : Rate (X := X) 0 (fun N _ => (NarrowHistoryWidthMountCm.width N).size) :=
      (((c 32).left (Rate.bits.add (c 1))).size)
    exact ((c 4).left hSz).add (c 4) |>.mono (Eventually.of_forall fun N _ => by
      have := BitTape.Genus.width_num (NarrowHistoryWidthMountCm.width N); omega)
  have hVis : Rate (X := X) 0 (fun N _ => NarrowHistoryWidthMountCm.visits N) :=
    (c 3000).left (Rate.bits.add (c 1))
  have hProj := residentProjFeeCap_rate [true, true, true, false] hHdr hN
  have hGas : Rate (X := X) 0 (fun N _ =>
      40 * width (num N) + 40 * width (num (NarrowHistoryWidthMountCm.width N)) +
        NarrowHistoryWidthMountCm.visits N + 40) :=
    ((((c 40).left hN).add ((c 40).left hWN)).add hVis).add (c 40)
  have hCub : Rate (X := X) 0 (fun N _ =>
      TreeIO.cubic NarrowHistoryWidthMountCm.program
        (40 * width (num N) + 40 * width (num (NarrowHistoryWidthMountCm.width N)) +
          NarrowHistoryWidthMountCm.visits N + 40)) :=
    (TreeIO.cubic_rate NarrowHistoryWidthMountCm.program hGas).widen (by norm_num)
  exact (((hProj.add (c 2)).add hCub).add (((c 4).left hWN).add (c 12))).mono
    (Eventually.of_forall fun N x => by unfold widthMountCap; dsimp only; omega)

section WidthMountExec
open private project first firstPort arm located from NarrowHistoryCapsMountCm
open private send inside from NarrowHistoryWidthMountCm

theorem widthMount_exec_bounded (m : Store NarrowHistoryShellMountCm.Tape Cell)
    (N n Q r headerW : ℕ) (seed : T)
    (read : m NarrowHistoryCapsMountCm.headerAt =
      tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (hHdr : width (CompactSourceArchivePlanCm.savedHeader N n Q r seed) ≤ headerW)
    (blank : m NarrowHistoryWidthMountCm.numericAt = []) :
    ∃ work, work ≤ widthMountCap N headerW ∧
      NarrowHistoryWidthMountCm.block.Exec m (NarrowHistoryWidthMountCm.placed m N) work := by
  let empty := RunBandPlanCm.emptyPair
  let wN := NarrowHistoryWidthMountCm.width N
  let input := NarrowHistoryCapsMountCm.bank m (TreeIO.state (num N) false) empty
  let armed := NarrowHistoryCapsMountCm.bank m (TreeIO.state (num N) true) empty
  let encoded := NarrowHistoryCapsMountCm.bank m (TreeIO.state (num wN) false) empty
  let waiting := Block.fill NarrowHistoryCapsMountCm.Scratch (NarrowHistoryWidthMountCm.placed m N)
  have head := located m N n Q r seed read
  have marked : arm.Exec input armed 1 := by
    apply Order.Control.exec
    rintro (_ | (p | _))
    · rfl
    · cases p <;> rfl
    · rfl
  have numeric := first.subrun (TreeIO.one (NarrowHistoryWidthMountCm.counted N))
    (m := armed) (s := encoded) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (p | _)) off
      · rfl
      · cases (off.symm.trans (first.forward p (firstPort p) rfl))
      · rfl)
  let data := tape (num wN)
  have posted : send.Exec encoded waiting (4 * data.length + 7) :=
    Block.move_exec (m := encoded) (s := waiting) (a := data) _ _ _ rfl blank rfl (by
      change (if NarrowHistoryWidthMountCm.numericAt = NarrowHistoryWidthMountCm.numericAt then data
        else m NarrowHistoryWidthMountCm.numericAt) = data
      rw [ite_eq_left rfl]) (by
      rintro (p | (q | s')) off target
      · have h : p ≠ NarrowHistoryWidthMountCm.numericAt := fun h => target (congrArg Sum.inl h)
        change m p = (if p = NarrowHistoryWidthMountCm.numericAt then data else m p)
        rw [ite_eq_right h]
      · cases q <;> first | rfl | exact (off rfl).elim
      · cases s' <;> rfl)
  have initial : NarrowHistoryCapsMountCm.bank m empty empty =
      Block.fill NarrowHistoryCapsMountCm.Scratch m := by
    funext i; rcases i with (_ | (p | p))
    · rfl
    · cases p <;> rfl
    · cases p <;> rfl
  have total := (((head.seq marked).seq numeric).seq posted)
  rw [initial] at total
  refine ⟨_, ?_, BitTape.Mod.Mount.hide_exec (P := inside) total⟩
  have hProjLe : ResidentTreeProjectionCm.fee [true, true, true, false]
      (CompactSourceArchivePlanCm.savedHeader N n Q r seed) ≤
      residentProjFeeCap [true, true, true, false] headerW (width (num N)) := by
    apply residentProj_fee_le [true, true, true, false] _ hHdr
    rw [NarrowBandContextWireCm.original]
  have hBillLe : TreeIO.bill NarrowHistoryWidthMountCm.program (num N) (num wN) false
      (NarrowHistoryWidthMountCm.visits N) ≤
      TreeIO.cubic NarrowHistoryWidthMountCm.program
        (40 * width (num N) + 40 * width (num wN) + NarrowHistoryWidthMountCm.visits N + 40) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    have hBit : width (T.bit false) ≤ 4 := by decide
    omega
  have hDataLen : data.length = width (num wN) := TreeIO.tape_len _
  unfold widthMountCap
  dsimp only [wN] at hBillLe hDataLen ⊢
  omega

end WidthMountExec

/-! ### Section 2. Bounded `NarrowOrdinalPlanMountCm` (`ordinalPlanCap`) -/

@[expose] def ordinalPlanCap (rowsLen count rowW ordM walkPrice : ℕ) : ℕ :=
  let rawLen := rowsLen * rowW
  let framedLen := rowsLen * (rowW + 1)
  let dataLen := count * (4 * count.size + 5)
  (((((3 * rawLen + 4 + 1 + 1) + 1 + (2 * framedLen + rowsLen + 2)) + 1 +
    Walk.price NarrowAcceptedOrdinalCm.program ordM rowsLen) + 1 +
    (4 * dataLen + 7)) + 1 + 1) + 1 + walkPrice + 1 + (4 * count.size + 6)

theorem ordinalPlanCap_mono {r₁ r₂ c₁ c₂ w₁ w₂ m₁ m₂ p₁ p₂ : ℕ}
    (hr : r₁ ≤ r₂) (hc : c₁ ≤ c₂) (hw : w₁ ≤ w₂) (hm : m₁ ≤ m₂) (hp : p₁ ≤ p₂) :
    ordinalPlanCap r₁ c₁ w₁ m₁ p₁ ≤ ordinalPlanCap r₂ c₂ w₂ m₂ p₂ := by
  unfold ordinalPlanCap
  dsimp only
  have h1 : r₁ * w₁ ≤ r₂ * w₂ := Nat.mul_le_mul hr hw
  have h2 : r₁ * (w₁ + 1) ≤ r₂ * (w₂ + 1) := Nat.mul_le_mul hr (by omega)
  have hSz : c₁.size ≤ c₂.size := Nat.size_le_size hc
  have h3 : c₁ * (4 * c₁.size + 5) ≤ c₂ * (4 * c₂.size + 5) :=
    Nat.mul_le_mul hc (by omega)
  have h4 := walk_price_mono NarrowAcceptedOrdinalCm.program hm hr
  omega

theorem ordinalPlanCap_rate {X : ℕ → Type} {η : ℝ}
    {rowsLen count rowW ordM walkPrice : Cost X}
    (hRows : Rate η rowsLen) (hCnt : Rate η count) (hRowW : Rate 0 rowW)
    (hOrdM : Rate 0 ordM) (hWalk : Rate η walkPrice) :
    Rate η (fun N x => ordinalPlanCap (rowsLen N x) (count N x) (rowW N x) (ordM N x) (walkPrice N x)) := by
  let c := Rate.c (X := X)
  have hSign : 0 ≤ η := hRows.sign
  have hRaw : Rate η (fun N x => rowsLen N x * rowW N x) := hRows.right hRowW
  have hFrm : Rate η (fun N x => rowsLen N x * (rowW N x + 1)) := hRows.right (hRowW.add (c 1))
  have hData : Rate η (fun N x => count N x * (4 * (count N x).size + 5)) :=
    hCnt.right (((c 4).left hCnt.size).add (c 5))
  have hOrdWalk : Rate η (fun N x => Walk.price NarrowAcceptedOrdinalCm.program (ordM N x) (rowsLen N x)) :=
    Walk.price_rate NarrowAcceptedOrdinalCm.program hOrdM hRows
  have hSum :=
    (((((((c 3).left hRaw).add ((c 2).left hFrm)).add hRows).add hOrdWalk).add
      ((c 4).left hData)).add hWalk).add (((c 4).left hCnt.size).widen hSign) |>.add ((c 30).widen hSign)
  exact hSum.mono (Eventually.of_forall fun N x => by unfold ordinalPlanCap; dsimp only; omega)

section OrdinalPlanExec
open private copy zero frame number move activate frameInput numberInput
  counterAt active queued plan clear from NarrowOrdinalPlanMountCm

private theorem range_records_len_le (count : ℕ) :
    (CompactIndexedSourceScanCm.records (List.range count)).length ≤ count * (4 * count.size + 5) := by
  unfold CompactIndexedSourceScanCm.records
  have hAll : ∀ i ∈ List.range count, (Packing.segment (num i)).length ≤ 4 * count.size + 5 := by
    intro i hi
    have hlt : i < count := List.mem_range.mp hi
    have hSz : i.size ≤ count.size := Nat.size_le_size hlt.le
    have hW := BitTape.Genus.width_num i
    simp only [Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]
    omega
  have hB : ∀ xs : List ℕ, (∀ i ∈ xs, (Packing.segment (num i)).length ≤ 4 * count.size + 5) →
      (batch num xs).length ≤ xs.length * (4 * count.size + 5) := by
    intro xs
    induction xs with
    | nil => intro _; simp [batch]
    | cons x tl ih =>
      intro h
      simp only [batch, List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      have h1 := h x List.mem_cons_self
      have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega
  simpa only [batch, List.length_range] using hB (List.range count) hAll

theorem ordinalPlanMount_exec_bounded {N n : ℕ} {outs : List (Outcome N (Accepted n))} {rows : List T}
    (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (M rowW : ℕ)
    (related : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (actual : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (hRowW : ∀ r ∈ rows, width (NarrowAcceptedOrdinalCm.raw r) ≤ rowW)
    (fit : NarrowOrdinalPlanMountCm.fits M (AcceptedFieldArchiveCm.accepted outs).length rows)
    (rs : List NarrowFieldPlanWalkCm.Outcome)
    (ran : NarrowFieldPlanWalkCm.block.Exec
      (NarrowFieldPlanWalkCm.start s w (List.range (AcceptedFieldArchiveCm.accepted outs).length))
      (NarrowFieldPlanWalkCm.done s w rs) (NarrowFieldPlanWalkCm.price w rs)) :
    let count := (AcceptedFieldArchiveCm.accepted outs).length
    ∃ paid, paid ≤ ordinalPlanCap rows.length count rowW M (NarrowFieldPlanWalkCm.price w rs) ∧
      NarrowOrdinalPlanMountCm.block.Exec (NarrowOrdinalPlanMountCm.start s w)
        (NarrowOrdinalPlanMountCm.done s w rs) paid := by
  intro count
  let is := List.range count
  let old := NarrowFieldPlanWalkCm.start s w []
  let tagged := rows.map NarrowAcceptedOrdinalCm.raw
  let raw := FieldArchiveDecodeCm.archive tagged
  let data := CompactIndexedSourceScanCm.records is
  let copied := NarrowOrdinalPlanMountCm.bank old (FieldArchiveDecodeCm.bank raw [] [] []) (fun _ => [])
  let initialized := NarrowOrdinalPlanMountCm.bank old (FieldArchiveDecodeCm.bank raw [] [] []) (Walk.place [] (num 0) [])
  let framed := NarrowOrdinalPlanMountCm.bank old (fun _ => []) (Walk.place (batch id tagged) (num 0) [])
  let listed := NarrowOrdinalPlanMountCm.bank old (fun _ => []) (Walk.place data (num count) [])
  let loaded := NarrowOrdinalPlanMountCm.bank (queued s w data) (fun _ => []) (Walk.place [] (num count) [])
  let ready := NarrowOrdinalPlanMountCm.bank (NarrowFieldPlanWalkCm.start s w is) (fun _ => []) (Walk.place [] (num count) [])
  have a : copy.Exec (NarrowOrdinalPlanMountCm.start s w) copied (3 * raw.length + 4) :=
    Block.copy_exec (m := NarrowOrdinalPlanMountCm.start s w) (s := copied) (a := raw)
      NarrowOrdinalPlanMountCm.archiveAt frameInput (by nofun) actual rfl rfl (by
      rintro (_ | (p | _)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have b : zero.Exec copied initialized 1 := by
    apply Order.Control.exec
    rintro (_ | (_ | p))
    · rfl
    · rfl
    · cases p <;> rfl
  have c := frame.subrun (NarrowCarrierArchiveFramesCm.reached tagged) (m := initialized) (s := framed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | (i | p)) no
      · rfl
      · cases i <;> first | rfl | cases (no.symm.trans (frame.forward .source frameInput rfl))
      · cases p <;> first | rfl | cases (no.symm.trans (frame.forward .output numberInput rfl)))
  have numeric : ∀ j : ℕ, 0 ≤ j → j ≤ 0 + count → NarrowAcceptedOrdinalCm.numeric M j := by
    intro j _ h
    exact fit.2 j (by simpa only [Nat.zero_add, count] using h)
  have listedRun := NarrowAcceptedOrdinalCm.numbered related 0 M fit.1 numeric
  dsimp only at listedRun
  rw [← List.range_eq_range', Nat.zero_add] at listedRun
  rw [show batch NarrowAcceptedOrdinalCm.raw rows = batch id tagged by
    simp only [tagged, batch, List.flatMap_map, id_eq]] at listedRun
  have d := number.subrun listedRun (m := framed) (s := listed) (fun _ => rfl) (fun _ => rfl) (by
    rintro (_ | (_ | i)) off
    · rfl
    · rfl
    · cases (off.symm.trans (number.forward i (.inr (.inr i)) rfl)))
  have e : move.Exec listed loaded (4 * data.length + 7) :=
    Block.move_exec (m := listed) (s := loaded) (a := data) numberInput NarrowOrdinalPlanMountCm.pendingAt (by nofun) rfl rfl rfl rfl (by
      rintro (((i | i) | b) | (_ | p)) off target
      · rfl
      · cases i <;> first | rfl | exact (target rfl).elim
      · cases b <;> rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have f : activate.Exec loaded ready 1 := by
    apply Order.Control.exec
    rintro (((i | i) | b) | (_ | _))
    · rfl
    · cases i <;> try rfl
      change (if data.head?.isSome then Cmd.push Cell.mark else Cmd.stay).act ([] : List Cell) =
        (if is.isEmpty then [] else [Cell.mark])
      exact active count
    · cases b <;> rfl
    · rfl
    · rfl
  have loading := (((((a.seq b).seq c).seq d).seq e).seq f)
  let clock := Walk.place [] (num count) []
  let planned := NarrowOrdinalPlanMountCm.bank (NarrowFieldPlanWalkCm.done s w rs) (fun _ => []) clock
  have run := plan.subrun ran
    (m := NarrowOrdinalPlanMountCm.bank (NarrowFieldPlanWalkCm.start s w (List.range count)) (fun _ => []) clock) (s := planned)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) off
      · cases (off.symm.trans (plan.forward i (.inl i) rfl))
      · rfl)
  have rest : clear.Exec planned (NarrowOrdinalPlanMountCm.done s w rs) ((tape (num count)).length + 2) :=
    Block.clear_exec (m := planned) (s := NarrowOrdinalPlanMountCm.done s w rs)
      (a := tape (num count)) counterAt rfl rfl (by
      rintro (_ | (_ | p)) off
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  refine ⟨_, ?_, (loading.seq run).seq rest⟩
  have hRawLen : raw.length ≤ rows.length * rowW := by
    have h1 := archive_length_le_mul tagged rowW (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact hRowW r hr)
    have hL : tagged.length = rows.length := List.length_map _
    change (FieldArchiveDecodeCm.archive tagged).length ≤ rows.length * rowW
    rwa [← hL]
  have hFrmLen : (batch id tagged).length ≤ rows.length * (rowW + 1) := by
    have h2 := Packing.batch_length id tagged (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hRowW r hr)
    have hL : tagged.length = rows.length := List.length_map _
    rwa [← hL]
  have hDataLen : data.length ≤ count * (4 * count.size + 5) := range_records_len_le count
  have hCntLen : (tape (num count)).length ≤ 4 * count.size + 4 := by
    rw [TreeIO.tape_len]; exact (BitTape.Genus.width_num count).trans (by omega)
  have hTagLen : tagged.length = rows.length := List.length_map _
  unfold ordinalPlanCap
  dsimp only
  rw [hTagLen]
  omega

end OrdinalPlanExec


/-! ### Section 3. Bounded `NarrowFieldShellPassCm`, `NarrowShellWindowQueueCm`, and `NarrowBandShellsCm` -/

private theorem bits_len_le_width (xs : List Bool) : xs.length ≤ width (.bits xs) := by
  induction xs with
  | nil => simp
  | cons b tl ih =>
    change tl.length + 1 ≤ width (.pair (.bit b) (.bits tl))
    rw [TreeIO.pair_width]; omega

private theorem size_le_width_num (n : ℕ) : n.size ≤ width (num n) := by
  have h := bits_len_le_width (BitXHeap.encode n.size n)
  rwa [BitXHeap.encode_length] at h

private theorem strip_size_le_trial_width {N : ℕ} (ctx : T) (R : BitYSource.Rank.Request N) :
    BitYPublic.Floor.Strip.size R.s ≤ width (Trial.request ctx R) := by
  have hq := size_le_width_num R.s.q
  have hM := size_le_width_num R.s.M
  have hV := size_le_width_num R.s.V
  have hQ := size_le_width_num R.s.Q
  have hr := size_le_width_num R.s.r
  have hsl := size_le_width_num R.s.slope
  unfold BitYPublic.Floor.Strip.size Trial.request BitYPublic.Floor.Strip.tree
  simp only [TreeIO.pair_width]
  omega

private theorem batch_id_len_le (xs : List T) (B : ℕ) (h : ∀ x ∈ xs, width x ≤ B) :
    (batch id xs).length ≤ xs.length * (B + 1) :=
  Packing.batch_length id xs h

open private fuel_num from NarrowCarrierRankWalkCm in
def groupOpeningBaseCap (N L C cap : ℕ) : ℕ :=
  let inW := L + 4 * C + 5
  let hdrW := L + 8 * C + 25
  let vis := (L + 2) ^ BitYSeed.exp fuel_num.fast + 25
  6 * inW + TreeIO.cubic NarrowCensusStartCm.program (40 * inW + 40 * hdrW + vis + 40) +
    hdrW + cap * NarrowRationalCarrierWidthCm.room N L + 60

open private fuel_num from NarrowCarrierRankWalkCm in
theorem groupOpeningBaseCap_rate {X : ℕ → Type} {η : ℝ}
    {L C cap : Cost X}
    (hL : Rate 0 L) (hC : Rate 0 C) (hCap : Rate η cap) :
    Rate η (fun N x => groupOpeningBaseCap N (L N x) (C N x) (cap N x)) := by
  let c := Rate.c (X := X)
  have hSign : 0 ≤ η := hCap.sign
  have hInW : Rate 0 (fun N x => L N x + 4 * C N x + 5) :=
    (hL.add ((c 4).left hC)).add (c 5)
  have hHdrW : Rate 0 (fun N x => L N x + 8 * C N x + 25) :=
    (hL.add ((c 8).left hC)).add (c 25)
  have hVis : Rate 0 (fun N x => (L N x + 2) ^ BitYSeed.exp fuel_num.fast + 25) :=
    ((hL.add (c 2)).pow _).add (c 25)
  have hGas : Rate 0 (fun N x =>
      40 * (L N x + 4 * C N x + 5) + 40 * (L N x + 8 * C N x + 25) +
        ((L N x + 2) ^ BitYSeed.exp fuel_num.fast + 25) + 40) :=
    ((((c 40).left hInW).add ((c 40).left hHdrW)).add hVis).add (c 40)
  have hCub : Rate η (fun N x => TreeIO.cubic NarrowCensusStartCm.program
      (40 * (L N x + 4 * C N x + 5) + 40 * (L N x + 8 * C N x + 25) +
        ((L N x + 2) ^ BitYSeed.exp fuel_num.fast + 25) + 40)) :=
    (TreeIO.cubic_rate NarrowCensusStartCm.program hGas).widen (by linarith)
  have hRoom : Rate 0 (fun N x => NarrowRationalCarrierWidthCm.room N (L N x)) :=
    NarrowUniformCarrierRateCm.retainedRoom_rate hL
  have hCapRoom : Rate η (fun N x => cap N x * NarrowRationalCarrierWidthCm.room N (L N x)) :=
    hCap.right hRoom
  exact (((((c 6).left hInW).widen hSign).add hCub).add (hHdrW.widen hSign)).add
    (hCapRoom.add ((c 60).widen hSign)) |>.mono
    (Eventually.of_forall fun N x => by unfold groupOpeningBaseCap; dsimp only; omega)

open private fuel_num from NarrowCarrierRankWalkCm in
theorem actual_wire_and_requests_le {N : ℕ} {entry : T} {bulk : Bool} {cap L C rawRoom : ℕ}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {gs : List (NarrowAddressRunsCm.Group N)} {out : List Cell} {w : Stream} {bits : List Bool} {wire : ℕ}
    (seen : NarrowPaidGroupCensusCm.Actual entry bulk cap L C rawRoom rh grh gs out w bits wire)
    (hRawW : ∀ g ∈ gs, ∀ t ∈ g.raw, width t ≤ L) :
    wire ≤ gs.length * groupOpeningBaseCap N L C cap + 6 * (NarrowAddressRunsCm.joined gs).length * (L + 1) ∧
    (NarrowAddressRunsCm.requests cap gs).length ≤
      gs.length * (L + 4 * C + 8) + (NarrowAddressRunsCm.joined gs).length * (L + 1) := by
  induction seen with
  | done w =>
    simp [NarrowAddressRunsCm.joined, NarrowAddressRunsCm.requests]
  | @next g gs ys out w first last later wireTail head _ tail ih =>
    obtain ⟨hWireTail, hReqTail⟩ := ih (fun g' hg' => hRawW g' (List.mem_cons_of_mem _ hg'))
    have hReqW : width (Trial.request g.head.ctx g.head.request) ≤ L := by
      have h1 := head.rational.ready.2.1
      rwa [← head.rational.same] at h1
    have hCapW : width (num cap) ≤ 4 * C + 4 := by
      have := BitTape.Genus.width_num cap
      have := head.rational.slots
      omega
    have hFuelW : width (num (NarrowCarrierRankWalkCm.fuel g.head.request.s)) ≤ 4 * C + 4 := by
      have := BitTape.Genus.width_num (NarrowCarrierRankWalkCm.fuel g.head.request.s)
      have := head.rational.counts
      omega
    have hSpareW : width (num (NarrowGroupedStripSpentCm.spare cap head.rational.paid.answers)) ≤ 4 * C + 4 := by
      have hLe : NarrowGroupedStripSpentCm.spare cap head.rational.paid.answers ≤ cap := by
        unfold NarrowGroupedStripSpentCm.spare; omega
      have hSz : (NarrowGroupedStripSpentCm.spare cap head.rational.paid.answers).size ≤ C :=
        (Nat.size_le_size hLe).trans head.rational.slots
      have := BitTape.Genus.width_num (NarrowGroupedStripSpentCm.spare cap head.rational.paid.answers)
      omega
    have hZeroW : width (num 0) ≤ 5 := by decide
    have hInW : width (NarrowCensusStartCm.input g.head.ctx g.head.request cap) ≤ L + 4 * C + 5 := by
      unfold NarrowCensusStartCm.input
      rw [TreeIO.pair_width]; omega
    have hHdr0W : width (NarrowCarrierRankWalkCm.header (Trial.request g.head.ctx g.head.request)
        0 (NarrowCarrierRankWalkCm.fuel g.head.request.s) cap) ≤ L + 8 * C + 25 := by
      unfold NarrowCarrierRankWalkCm.header
      simp only [TreeIO.pair_width]; omega
    have hHdrEndW : width (NarrowCarrierRankWalkCm.header (Trial.request g.head.ctx g.head.request)
        (NarrowCarrierRankWalkCm.fuel g.head.request.s) 0
        (NarrowGroupedStripSpentCm.spare cap head.rational.paid.answers)) ≤ L + 8 * C + 25 := by
      unfold NarrowCarrierRankWalkCm.header
      simp only [TreeIO.pair_width]; omega
    have hVis : NarrowCensusStartCm.visits g.head.request.s ≤ (L + 2) ^ BitYSeed.exp fuel_num.fast + 25 := by
      have hSz : BitYPublic.Floor.Strip.size g.head.request.s ≤ L :=
        (strip_size_le_trial_width g.head.ctx g.head.request).trans hReqW
      unfold NarrowCensusStartCm.visits
      have hPow := Nat.pow_le_pow_left (show BitYPublic.Floor.Strip.size g.head.request.s + 2 ≤ L + 2 by omega)
        (BitYSeed.exp fuel_num.fast)
      omega
    have hBill : TreeIO.bill NarrowCensusStartCm.program
        (NarrowCensusStartCm.input g.head.ctx g.head.request cap)
        (NarrowCarrierRankWalkCm.header (Trial.request g.head.ctx g.head.request)
          0 (NarrowCarrierRankWalkCm.fuel g.head.request.s) cap)
        true (NarrowCensusStartCm.visits g.head.request.s) ≤
        TreeIO.cubic NarrowCensusStartCm.program
          (40 * (L + 4 * C + 5) + 40 * (L + 8 * C + 25) +
            ((L + 2) ^ BitYSeed.exp fuel_num.fast + 25) + 40) := by
      apply TreeIO.cubic_bound
      unfold TreeIO.visits
      have hBit : width (T.bit true) ≤ 4 := by decide
      omega
    have hClear : NarrowGroupedStripTranscriptCm.clearCap g cap head.rational.paid.answers ys
        (NarrowAddressRunsCm.requests cap gs) ≤
        (L + 8 * C + 25) + cap * NarrowRationalCarrierWidthCm.room N L := by
      apply (NarrowGroupedStripCleanupCm.cap g cap head.rational.paid.answers ys _).trans
      unfold NarrowGroupedStripCleanupCm.envelope
      have hCarried := NarrowUniformGroupWorkCm.carried head.group
      have hEntriesW : ∀ x ∈ NarrowCensusFieldMountCm.entries 0 head.rational.paid.answers,
          width x ≤ NarrowRationalCarrierWidthCm.room N L := by
        intro x hx
        have hStored := head.rational.paid.stored
        rw [← hStored] at hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hCarried r hr
      have hEntriesLen : (NarrowCensusFieldMountCm.entries 0 head.rational.paid.answers).length ≤ cap :=
        (NarrowActualCensusChargesCm.entries_count 0 _).trans_le head.rational.paid.fit
      have hArchLen : (FieldArchiveDecodeCm.archive (NarrowCensusFieldMountCm.entries 0 head.rational.paid.answers)).length ≤
          cap * NarrowRationalCarrierWidthCm.room N L :=
        (NarrowReachedGroupBillsCm.archive_width _ _ hEntriesW).trans (Nat.mul_le_mul_right _ hEntriesLen)
      omega
    have hRawLen : (batch id g.raw).length ≤ g.raw.length * (L + 1) :=
      batch_id_len_le g.raw L (hRawW g List.mem_cons_self)
    have hRawCnt : g.raw.length = g.jobs.length := List.length_map _
    have hOpen : NarrowReachedGroupBillsCm.opening g.head.ctx g.head.request cap g.raw
        (NarrowGroupedStripTranscriptCm.clearCap g cap head.rational.paid.answers ys
          (NarrowAddressRunsCm.requests cap gs)) ≤
        groupOpeningBaseCap N L C cap + 6 * (g.jobs.length * (L + 1)) := by
      unfold NarrowReachedGroupBillsCm.opening NarrowGroupSliceCm.cost NarrowPaidGroupCm.fare
        groupOpeningBaseCap
      dsimp only
      rw [TreeIO.tape_len]
      rw [hRawCnt] at hRawLen
      omega
    constructor
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul, NarrowAddressRunsCm.joined, List.flatMap_cons,
        List.length_append] at hWireTail ⊢
      have hMulAssoc : 6 * (g.jobs.length * (L + 1)) = 6 * g.jobs.length * (L + 1) := by ring
      rw [hMulAssoc] at hOpen
      have h6 : 6 * (g.jobs.length + (List.flatMap NarrowAddressRunsCm.Group.jobs gs).length) * (L + 1) =
          6 * g.jobs.length * (L + 1) + 6 * (List.flatMap NarrowAddressRunsCm.Group.jobs gs).length * (L + 1) := by ring
      rw [h6]; omega
    · simp only [NarrowAddressRunsCm.requests, NarrowGroupSliceCm.stream, List.length_cons,
        List.length_append, Packing.segment, TreeIO.tape_len,
        Nat.add_mul, Nat.one_mul, NarrowAddressRunsCm.joined, List.flatMap_cons, List.length_nil] at hReqTail ⊢
      have hInW' : width (NarrowGroupFramesCm.groupInput cap g.head) ≤ L + 4 * C + 5 := hInW
      rw [hRawCnt] at hRawLen
      omega

/-- Closed-form upper bound on `(NarrowFieldShellPassCm.block k).Exec` work for a single window pass. -/
def fieldShellPassCap (N lo hi : ℕ) (bulk : Bool) (cap L C rawRoom : ℕ)
    (groupsLen fieldsLen jsLen jsRowFeeCap jsFrameCap : ℕ)
    (ordRowsLen ordCount ordRowW ordM walkPrice : ℕ) : ℕ :=
  let grpM := NarrowChronologicalGroupFramesCm.room L C
  let wireCap := groupsLen * groupOpeningBaseCap N L C cap + 6 * fieldsLen * (L + 1)
  let reqLenCap := groupsLen * (L + 4 * C + 8) + fieldsLen * (L + 1)
  let grpWorkCap := groupsLen * (rawRoom * (NarrowRationalCallbackFareCm.fare NarrowPacketGroupedPassCm.entry bulk N L C + 2)) +
    wireCap + fieldsLen * NarrowActualCensusChargesCm.perField cap
      (NarrowRationalCarrierWidthCm.room N L) L
      (NarrowUniformCarrierFareCm.fare NarrowPacketGroupedPassCm.entry N L (NarrowRationalCarrierWidthCm.room N L))
  let pktPriceCap := jsLen * (jsRowFeeCap + 2 + 3 * (jsFrameCap + 1)) + 7
  let grpFeeCap := Walk.price NarrowGroupFramesCm.program grpM fieldsLen + 1 + 4 * reqLenCap + 7 + 1 + (grpWorkCap + 1)
  let passWorkCap := pktPriceCap + 6 + 1 + (4 * (fieldsLen * (L + 1)) + 7 + 1 + grpFeeCap)
  let allow := NarrowOrderedGroupDepthCm.allowance NarrowPacketGroupedPassCm.entry bulk N L C cap rawRoom groupsLen fieldsLen
  let shellM := shellFrameRoomCap (decodedArchiveRoom N L) lo.size hi.size
  let archShellCap := 2 * (allow * (shellM + 1)) + allow + 2 + 1 +
    Walk.price NarrowShellRequestFramesCm.code shellM allow
  let shellWorkCap := passWorkCap + 1 + (4 * allow + 7) + 1 + archShellCap
  ordinalPlanCap ordRowsLen ordCount ordRowW ordM walkPrice + 1 +
    (4 * (jsLen * (jsFrameCap + 1)) + 7) + 1 + shellWorkCap

open private keep from NarrowShellWindowQueueCm in
private theorem readyWorker_len_le (s : Store FreshSetupEntryCm.Tape Cell) (win : Window) (b : T) (cap : ℕ)
    (p : NarrowShellWindowQueueCm.Worker) (hKeepFalse : keep (.inl p) = false) :
    (NarrowShellWindowQueueCm.readyWorker s win b cap p).length ≤
      max (width win.tree) (width (NarrowGroupFramesCm.context none cap)) := by
  rcases p with (((((p1 | p2) | p3) | p4) | (p5 | p6)) | ((p7 | (p8 | p9)) | (p10 | p11)))
  · cases hKeepFalse
  · cases p2 <;> exact Nat.zero_le _
  · cases p3 with
    | resident =>
      change (tape win.tree).length ≤ _
      rw [TreeIO.tape_len]; exact le_max_left _ _
    | _ => exact Nat.zero_le _
  · cases p4 <;> exact Nat.zero_le _
  · cases p5 <;> exact Nat.zero_le _
  · cases p6 <;> exact Nat.zero_le _
  · rcases p7 with (q1 | (⟨⟩ | (q2 | q3)))
    · cases q1 <;> exact Nat.zero_le _
    · exact Nat.zero_le _
    · cases q2 <;> exact Nat.zero_le _
    · cases q3 <;> exact Nat.zero_le _
  · cases p8 with
    | ctx =>
      change (tape (NarrowGroupFramesCm.context none cap)).length ≤ _
      rw [TreeIO.tape_len]; exact le_max_right _ _
    | _ => exact Nat.zero_le _
  · rcases p9 with (q1 | ((q2 | (q3 | (q4 | q5))) | q6))
    · cases q1 <;> exact Nat.zero_le _
    · rcases q2 with (a | (b | c))
      · cases a <;> exact Nat.zero_le _
      · cases b <;> exact Nat.zero_le _
      · exact Nat.zero_le _
    · cases q3 <;> exact Nat.zero_le _
    · cases q4 <;> exact Nat.zero_le _
    · cases q5 <;> exact Nat.zero_le _
    · exact Nat.zero_le _
  · cases p10 <;> exact Nat.zero_le _
  · cases p11 with
    | ctx => cases hKeepFalse
    | _ => exact Nat.zero_le _

open private stepState from NarrowFieldPacketRequestsCm in
/-- Bounded `(NarrowFieldShellPassCm.block k).Exec` + `draw_block_exec_tape_len_le` cleanup bound. -/
theorem fieldShellPass_of_read_bounded
    {N nGrp m L Cbound rawBound lo hi maxFields : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (k : Kind) (s : Store FreshSetupEntryCm.Tape Cell) (win : Window)
    (outsGrp : List (Outcome N (Accepted nGrp))) (rowsGrp : List T)
    (hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp)
    (hAccLen : (accepted outsGrp).length = m + 1)
    (hArchive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw))
    (pl : ShiftedWindowPlan N m (accepted outsGrp) s win k L Cbound rawBound)
    (hFieldsLe : (joined (pl.ps.map Plan.group)).length ≤ maxFields)
    (groupsCap jsLenCap jsRowFeeCap jsFrameCap ordRowW ordM walkPriceCap : ℕ)
    (hGroupsLe : pl.ps.length ≤ groupsCap)
    (hJsLenLe : pl.js.length ≤ jsLenCap)
    (hJsRowFee : ∀ j ∈ pl.js, NarrowFieldPacketRequestsCm.rowFee j ≤ jsRowFeeCap)
    (hJsFrame : ∀ j ∈ pl.js, width j.packet ≤ jsFrameCap ∧ ∀ k', width (j.request k') ≤ jsFrameCap)
    (hOrdRowW : ∀ r ∈ rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ ordRowW)
    (hOrdFit : NarrowOrdinalPlanMountCm.fits ordM (accepted outsGrp).length rowsGrp)
    (hWalkPriceLe : NarrowFieldPlanWalkCm.price win pl.rs ≤ walkPriceCap)
    {fair : Stream} {word tail : List Bool} {out : List Cell}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (NarrowOrderedGroupReaderCm.reader rh cg (NarrowPacketGroupedPassCm.bulk k) pl.ps).read word =
      some (out, tail)) :
    let cap := scheduledCap N k
    let b := BandLowerDependenciesCm.bounds lo hi
    let rs := canonShellList (N := N) (accepted outsGrp) m lo hi win.rational win.upper
      (parent win k) (span win k) (maxFields * cap) (NarrowPacketGroupedPassCm.bulk k) out
    let wCap := fieldShellPassCap N lo hi (NarrowPacketGroupedPassCm.bulk k) cap L Cbound rawBound
      groupsCap maxFields jsLenCap jsRowFeeCap jsFrameCap
      rowsGrp.length (accepted outsGrp).length ordRowW ordM walkPriceCap
    ∃ (used : List Bool) (work : ℕ) (finished : Store NarrowShellWindowQueueCm.Worker Cell),
      word = used ++ tail ∧
      Draw.Covers fair 0 used ∧
      work ≤ wCap ∧
      (NarrowFieldShellPassCm.block k).Exec
        (NarrowShellWindowQueueCm.readyWorker s win b cap) finished used work ∧
      finished NarrowFieldShellPassCm.output = batch BandShellRequestsCm.input (rs.filterMap id) ∧
      (∀ p, finished (.inl (.inl (.inl (.inl (.inl p))))) = s p) ∧
      finished (.inr (.inr (.inr .ctx))) = tape b ∧
      NarrowShellWindowQueueCm.cleanup finished
        (max (width win.tree) (width (NarrowGroupFramesCm.context none cap)) + work) ∧
      (rs.filterMap id).length ≤ maxFields * cap ∧
      (∀ r ∈ rs.filterMap id, width r.archive.tree ≤ decodedArchiveRoom N L) ∧
      ∀ r ∈ rs.filterMap id,
        ValidShellReq (N := N) (accepted outsGrp) m lo hi win.rational win.upper
          (parent win k) (span win k) (NarrowPacketGroupedPassCm.bulk k) r ∧
        StripOrigin (N := N) (accepted outsGrp) win.height (parent win k) (span win k) r.archive := by
  intro cap b rs wCap
  have ⟨hOutEq, hRsLen, hRsValid⟩ :=
    decode_ordered_reader (lo := lo) (hi := hi) pl.ps hFieldsLe pl.fieldProps pl.headRatEq hCov hRead
  have ⟨hOutAllow, hRsAllow, _, _, _, hRsTreeW⟩ :=
    decode_ordered_reader_sized (lo := lo) (hi := hi) (L := L) pl.ps hFieldsLe pl.fieldProps pl.headRatEq hCov hRead
  let allowCap := NarrowOrderedGroupDepthCm.allowance NarrowPacketGroupedPassCm.entry
    (NarrowPacketGroupedPassCm.bulk k) N L Cbound cap rawBound groupsCap maxFields
  have hAllowLe : NarrowOrderedGroupDepthCm.allowance NarrowPacketGroupedPassCm.entry
      (NarrowPacketGroupedPassCm.bulk k) N L Cbound cap rawBound pl.ps.length
      (joined (pl.ps.map Plan.group)).length ≤ allowCap := by
    unfold allowCap NarrowOrderedGroupDepthCm.allowance
    have h1 := Nat.mul_le_mul_right
      (rawBound * (NarrowRationalCallbackFareCm.fare NarrowPacketGroupedPassCm.entry (NarrowPacketGroupedPassCm.bulk k) N L Cbound + 2))
      hGroupsLe
    have h2 := Nat.mul_le_mul_right (NarrowOrderedGroupDepthCm.fixed N L Cbound cap) hGroupsLe
    have h3 := Nat.mul_le_mul_right (6 * (L + 1)) hFieldsLe
    have h4 := Nat.mul_le_mul_right
      (NarrowActualCensusChargesCm.perField cap (NarrowRationalCarrierWidthCm.room N L) L
        (NarrowUniformCarrierFareCm.fare NarrowPacketGroupedPassCm.entry N L (NarrowRationalCarrierWidthCm.room N L)))
      hFieldsLe
    omega
  have hOutLen : out.length ≤ allowCap := hOutAllow.trans hAllowLe
  have hRsLenRaw : rs.length ≤ allowCap := hRsAllow.trans hAllowLe
  let shellM := shellFrameRoomCap (decodedArchiveRoom N L) lo.size hi.size
  have hShellM : NarrowPacketShellPassCm.fits lo hi shellM rs :=
    shellFrameRoomCap_fits lo hi rs le_rfl le_rfl hRsTreeW
      (fun r hr => ⟨(hRsValid r hr).1.loEq, (hRsValid r hr).1.hiEq⟩)
  obtain ⟨used, wire, hWordEq, hActual⟩ := NarrowOrderedGroupReaderCm.reached hCov hRead
  obtain ⟨rational, hTrace, hRatLe⟩ := NarrowPaidGroupCensusCm.projected hActual
  obtain ⟨grpWork, hPaid, hGrpWorkLe⟩ := NarrowUniformGroupWorkCm.projected hTrace
  have hWidths := NarrowChronologicalGroupFramesCm.flat_width pl.ps
  have hRawW : ∀ g ∈ pl.ps.map Plan.group, ∀ t ∈ g.raw, width t ≤ L := by
    intro g hg t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact hWidths j (List.mem_flatMap.mpr ⟨g, hg, hj⟩)
  obtain ⟨hWireLe, hReqLenLe⟩ := actual_wire_and_requests_le hActual hRawW
  have hReady := NarrowChronologicalGroupFramesCm.fits (cap := cap)
    (joined (pl.ps.map Plan.group)) pl.hSlots hWidths
  have hInit := NarrowChronologicalGroupFramesCm.initial cap L Cbound pl.hSlots
  have hFrames : batch id (pl.js.map (fun j => j.request k)) =
      batch NarrowGroupFramesCm.template (joined (pl.ps.map Plan.group)) := by
    rw [batch, List.flatMap_map]; exact pl.requestsEq
  obtain ⟨hPass, hFair⟩ := NarrowChronologicalPacketMountCm.reached k pl.js []
    hFrames pl.validGroups hReady hInit hPaid
  have hData : NarrowPacketGroupedPassCm.bank
      (NarrowPacketGroupedPassCm.drain (NarrowFieldPacketRequestsCm.finished pl.js) k)
      (NarrowGroupedPassCm.finished (NarrowGroupFramesCm.last none (joined (pl.ps.map Plan.group)))
        cap (out ++ [])) NarrowPacketGroupedPassCm.output =
      FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw) := by
    change out ++ [] = _; rw [List.append_nil]; exact hOutEq
  have hShell := NarrowPacketShellPassCm.continued hPass lo hi shellM rs hData hShellM
  have hWalk' : NarrowFieldPlanWalkCm.block.Exec
      (NarrowFieldPlanWalkCm.start s win (List.range (accepted outsGrp).length))
      (NarrowFieldPlanWalkCm.done s win pl.rs) (NarrowFieldPlanWalkCm.price win pl.rs) := by
    simpa only [hAccLen, CompactIndexedSourceScanCm.poolOrdinals] using pl.walkExec
  obtain ⟨ordPaid, hOrdPaidLe, hOrd⟩ := ordinalPlanMount_exec_bounded s win ordM ordRowW
    hTypedGrp hArchive hOrdRowW hOrdFit pl.rs hWalk'
  have hPut : NarrowFieldShellPassCm.put
      (NarrowPacketShellPassCm.bank
        (NarrowPacketGroupedPassCm.bank (NarrowFieldPacketRequestsCm.unopened []) (NarrowGroupedPassCm.start [] cap []))
        (NarrowArchiveShellMountCm.bank (fun _ => []) (Walk.place [] b [])))
      (NarrowFieldPacketRequestsCm.unopened pl.js NarrowFieldPacketRequestsCm.pendingAt) =
      NarrowPacketShellPassCm.bank
        (NarrowPacketGroupedPassCm.bank (NarrowFieldPacketRequestsCm.unopened pl.js) (NarrowGroupedPassCm.start [] cap []))
        (NarrowArchiveShellMountCm.start lo hi []) := by
    funext p
    rcases p with ((p | p) | (p | p))
    · rcases p with (p | p)
      · cases p <;>
          simp [NarrowFieldShellPassCm.put, NarrowFieldShellPassCm.packetAt,
            NarrowPacketShellPassCm.bank, NarrowPacketGroupedPassCm.bank,
            NarrowFieldPacketRequestsCm.unopened, NarrowFieldPacketRequestsCm.pendingAt,
            stepState, NarrowFieldPacketRequestsCm.bank, Walk.bank]
      · have hne : (Sum.inl (Sum.inl (Sum.inr p)) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
        simp only [NarrowFieldShellPassCm.put, hne, ite_false]
        rcases p with (⟨⟩ | (p | p)) <;> rfl
    · have hne : (Sum.inl (Sum.inr p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]; rfl
    · have hne : (Sum.inr (Sum.inl p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]; cases p <;> rfl
    · have hne : (Sum.inr (Sum.inr p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]; rfl
  have hPlanMatches : NarrowOrdinalPlanMountCm.done s win pl.rs NarrowOrdinalPlanMountCm.resultAt =
      NarrowFieldPacketRequestsCm.unopened pl.js NarrowFieldPacketRequestsCm.pendingAt := pl.streamEq
  have hFieldPass := NarrowFieldShellPassCm.mounted hOrd hPlanMatches rfl (hPut ▸ hShell)
  refine ⟨used, _, _, hWordEq, hFair, ?_, hFieldPass, rfl, fun _ => rfl, rfl, ?_, hRsLen, hRsTreeW, hRsValid⟩
  · -- Arithmetic work bound `≤ wCap`
    have hOrdLe : ordPaid ≤ ordinalPlanCap rowsGrp.length (accepted outsGrp).length ordRowW ordM walkPriceCap :=
      hOrdPaidLe.trans (ordinalPlanCap_mono le_rfl le_rfl le_rfl le_rfl hWalkPriceLe)
    have hJsInLen : (NarrowFieldPacketRequestsCm.unopened pl.js NarrowFieldPacketRequestsCm.pendingAt).length ≤
        jsLenCap * (jsFrameCap + 1) := by
      change (NarrowFieldPacketRequestsCm.input pl.js).length ≤ _
      rw [NarrowFieldPacketRequestsCm.input_frames]
      have h1 := batch_id_len_le (pl.js.map NarrowFieldPacketRequestsCm.Job.packet) jsFrameCap (by
        intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; exact (hJsFrame j hj).1)
      rw [List.length_map] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hJsLenLe)
    have hPktLe : NarrowFieldPacketRequestsCm.price pl.js ≤ jsLenCap * (jsRowFeeCap + 2 + 3 * (jsFrameCap + 1)) + 7 := by
      have h1 := NarrowFieldPacketRequestsCm.affine pl.js jsRowFeeCap jsFrameCap hJsRowFee (fun j hj => (hJsFrame j hj).2)
      exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hJsLenLe) _)
    have hJoinedTmplLen : (batch NarrowGroupFramesCm.template (joined (pl.ps.map Plan.group))).length ≤
        maxFields * (L + 1) := by
      have h1 := Packing.batch_length NarrowGroupFramesCm.template (joined (pl.ps.map Plan.group)) hWidths
      exact h1.trans (Nat.mul_le_mul_right _ hFieldsLe)
    have hWalkGrpLe : Walk.price NarrowGroupFramesCm.program
        (NarrowChronologicalGroupFramesCm.room L Cbound) (joined (pl.ps.map Plan.group)).length ≤
        Walk.price NarrowGroupFramesCm.program (NarrowChronologicalGroupFramesCm.room L Cbound) maxFields :=
      walk_price_mono _ le_rfl hFieldsLe
    have hGroupsLenEq : (pl.ps.map Plan.group).length = pl.ps.length := List.length_map _
    have hWireBound : wire ≤ groupsCap * groupOpeningBaseCap N L Cbound cap + 6 * maxFields * (L + 1) := by
      have h1 := Nat.mul_le_mul_right (groupOpeningBaseCap N L Cbound cap) (hGroupsLenEq.trans_le hGroupsLe)
      have h2 := Nat.mul_le_mul_right (L + 1) (Nat.mul_le_mul_left 6 hFieldsLe)
      dsimp only [cap] at h1 ⊢
      omega
    have hReqBound : (NarrowAddressRunsCm.requests cap (pl.ps.map Plan.group)).length ≤
        groupsCap * (L + 4 * Cbound + 8) + maxFields * (L + 1) := by
      have h1 := Nat.mul_le_mul_right (L + 4 * Cbound + 8) (hGroupsLenEq.trans_le hGroupsLe)
      have h2 := Nat.mul_le_mul_right (L + 1) hFieldsLe
      dsimp only [cap] at ⊢
      omega
    have hRatBound : rational ≤ groupsCap * (rawBound * (NarrowRationalCallbackFareCm.fare
        NarrowPacketGroupedPassCm.entry (NarrowPacketGroupedPassCm.bulk k) N L Cbound + 2)) :=
      hRatLe.trans (Nat.mul_le_mul_right _ (hGroupsLenEq.trans_le hGroupsLe))
    have hGrpWorkBound : grpWork ≤
        groupsCap * (rawBound * (NarrowRationalCallbackFareCm.fare
          NarrowPacketGroupedPassCm.entry (NarrowPacketGroupedPassCm.bulk k) N L Cbound + 2)) +
        (groupsCap * groupOpeningBaseCap N L Cbound cap + 6 * maxFields * (L + 1)) +
        maxFields * NarrowActualCensusChargesCm.perField cap (NarrowRationalCarrierWidthCm.room N L) L
          (NarrowUniformCarrierFareCm.fare NarrowPacketGroupedPassCm.entry N L
            (NarrowRationalCarrierWidthCm.room N L)) := by
      have h3 := Nat.mul_le_mul_right
        (NarrowActualCensusChargesCm.perField cap (NarrowRationalCarrierWidthCm.room N L) L
          (NarrowUniformCarrierFareCm.fare NarrowPacketGroupedPassCm.entry N L
            (NarrowRationalCarrierWidthCm.room N L)))
        hFieldsLe
      dsimp only [NarrowPacketGroupedPassCm.entry, cap] at h3 hRatBound hWireBound hGrpWorkLe ⊢
      omega
    have hBatchRsLen : (batch NarrowShellRequestFramesCm.raw rs).length ≤ allowCap * (shellM + 1) := by
      have h1 := Packing.batch_length NarrowShellRequestFramesCm.raw rs (fun r hr => (hShellM r hr).2.1)
      exact h1.trans (Nat.mul_le_mul_right _ hRsLenRaw)
    have hWalkShellLe : Walk.price NarrowShellRequestFramesCm.code shellM rs.length ≤
        Walk.price NarrowShellRequestFramesCm.code shellM allowCap :=
      walk_price_mono _ le_rfl hRsLenRaw
    have hOutAtLen : (NarrowPacketGroupedPassCm.bank
        (NarrowPacketGroupedPassCm.drain (NarrowFieldPacketRequestsCm.finished pl.js) k)
        (NarrowGroupedPassCm.finished (NarrowGroupFramesCm.last none (joined (pl.ps.map Plan.group)))
          cap (out ++ [])) NarrowPacketGroupedPassCm.output).length ≤ allowCap := by
      change (out ++ []).length ≤ _; rw [List.append_nil]; exact hOutLen
    dsimp only [wCap]
    unfold fieldShellPassCap NarrowPacketGroupedPassCm.price NarrowGroupedPassCm.fee
      NarrowArchiveShellMountCm.price
    dsimp only [allowCap, shellM] at hBatchRsLen hWalkShellLe hOutAtLen hRsLenRaw ⊢
    omega
  · -- Cleanup bound via `draw_block_exec_tape_len_le`!
    intro p hKeepFalse
    unfold NarrowShellWindowQueueCm.cleared
    split_ifs
    · exact Nat.zero_le _
    · have hLen := draw_block_exec_tape_len_le _ hFieldPass p
      have hInitLe := readyWorker_len_le s win b cap p hKeepFalse
      change (NarrowFieldShellPassCm.bank _ _ p).length ≤ _
      dsimp only [NarrowShellWindowQueueCm.readyWorker] at hInitLe
      omega


section WindowQueueAndBandShells
open private worker gather keep from NarrowShellWindowQueueCm
open NarrowShellWindowQueueCm (setupAt shellContext)
open private source save rearm copyWindow even odd accept idle parity from NarrowBandShellsCm
open NarrowBandShellsCm (sources)

/-- Closed-form upper bound on one `NarrowShellWindowQueueCm.lapKind k` step. -/
@[expose] def shellWindowNextCap (winW cap newLen passWorkCap : ℕ) : ℕ :=
  let ctxLen := 4 * cap.size + 8
  let cleanCap := max winW ctxLen + passWorkCap
  ((2 * winW + 2) + 1 + (3 * ctxLen + 4)) + 1 + passWorkCap + 1 +
    ((2 * newLen + 2) + 1 + (cleanCap + 1))

theorem shellWindowNext_exec_bounded {s : Store FreshSetupEntryCm.Tape Cell} {b : T} {cap : ℕ} {w : Window}
    (k : Kind) (ws : List Window) (prior new : List Cell)
    {done : Store NarrowShellWindowQueueCm.Worker Cell} {coins : List Bool} {work bound : ℕ}
    (ran : (NarrowFieldShellPassCm.block k).Exec (NarrowShellWindowQueueCm.readyWorker s w b cap) done coins work)
    (newRows : done NarrowFieldShellPassCm.output = new)
    (same : ∀ p, done (setupAt p) = s p) (bounds : done shellContext = tape b)
    (room : NarrowShellWindowQueueCm.cleanup done bound)
    {winW newCap passCap : ℕ}
    (hWinW : width w.tree ≤ winW) (hNew : new.length ≤ newCap) (hWork : work ≤ passCap)
    (hBound : bound ≤ max winW (4 * cap.size + 8) + passCap) :
    ∃ paid, paid ≤ shellWindowNextCap winW cap newCap passCap ∧
      (NarrowShellWindowQueueCm.lapKind k).Exec
        (NarrowShellWindowQueueCm.place s b cap (w :: ws) prior)
        (NarrowShellWindowQueueCm.place s b cap ws (new ++ prior)) coins paid := by
  let pending := CorrectedBandTargetQueueCm.queue ws
  let clock := tape (NarrowGroupFramesCm.context none cap)
  let ready := NarrowShellWindowQueueCm.bank (NarrowShellWindowQueueCm.readyWorker s w b cap) pending prior clock
  let after := NarrowShellWindowQueueCm.bank done pending prior clock
  let archived := NarrowShellWindowQueueCm.bank (NarrowShellWindowQueueCm.cleared done) pending (new ++ prior) clock
  have head := (NarrowShellWindowQueueCm.header_read s b cap w ws prior).seq
    (NarrowShellWindowQueueCm.cap_loaded s b cap w ws prior)
  have scanned := worker.drawRun ran (m := ready) (s := after) (fun _ => rfl) (fun _ => rfl) (by
    rintro (i | p) h
    · cases (h.symm.trans (worker.forward i (.inl i) rfl))
    · cases p <;> rfl)
  have saveRun := gather.subrun (Wire.Cat.exec new prior) (m := after) (s := archived)
    (by intro i; cases i <;> first | rfl | exact newRows.symm)
    (by
      intro i; cases i
      · change [] = (if NarrowFieldShellPassCm.output = NarrowFieldShellPassCm.output then []
          else done NarrowFieldShellPassCm.output)
        rw [ite_eq_left rfl]
      · rfl)
    (by
      rintro (i | i) off
      · by_cases h : i = NarrowFieldShellPassCm.output
        · subst i; cases (off.symm.trans (gather.forward .x (.inl NarrowFieldShellPassCm.output) rfl))
        · dsimp only [after, archived, NarrowShellWindowQueueCm.bank, NarrowShellWindowQueueCm.cleared]
          rw [ite_eq_right h]
      · cases i <;> first | rfl | cases (off.symm.trans (gather.forward .out NarrowShellWindowQueueCm.outputAt rfl)))
  have wipe := Sweep.exec keep archived bound (by
    rintro (p | p) off
    · exact room p off
    · cases p <;> cases off)
  have last : Sweep.retain keep archived = NarrowShellWindowQueueCm.place s b cap ws (new ++ prior) := by
    funext i
    rcases i with ((((((p | q) | e) | u) | f) | ((p | q) | (a | x))) | j)
    · exact same p
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · cases x <;> first | rfl | exact bounds
    · cases j <;> rfl
  rw [last] at wipe
  refine ⟨_, ?_, by simpa only [NarrowShellWindowQueueCm.lapKind, List.nil_append, List.append_nil] using
    (head.draw.seq scanned).seq (saveRun.seq wipe).draw⟩
  have hClockLen : (tape (NarrowGroupFramesCm.context none cap)).length ≤ 4 * cap.size + 8 := by
    rw [TreeIO.tape_len]
    unfold NarrowGroupFramesCm.context
    simp only [Option.elim_none, TreeIO.pair_width, TreeIO.nil_width]
    have := BitTape.Genus.width_num cap
    omega
  unfold shellWindowNextCap
  dsimp only
  have hBound' : bound ≤ max winW (4 * cap.size + 8) + passCap := hBound
  omega

/-- Bounded single-pass `NarrowShellWindowQueueCm.lapKind k` execution from `fieldShellPass_of_read_bounded`. -/
theorem lapKind_exec_of_read_bounded
    {N nGrp m L Cbound rawBound lo hi maxFields : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (k : Kind) (s : Store FreshSetupEntryCm.Tape Cell) (win : Window)
    (ws : List Window) (prior : List Cell)
    (outsGrp : List (Outcome N (Accepted nGrp))) (rowsGrp : List T)
    (hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp)
    (hAccLen : (accepted outsGrp).length = m + 1)
    (hArchive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw))
    (pl : ShiftedWindowPlan N m (accepted outsGrp) s win k L Cbound rawBound)
    (hFieldsLe : (joined (pl.ps.map Plan.group)).length ≤ maxFields)
    (groupsCap jsLenCap jsRowFeeCap jsFrameCap ordRowW ordM walkPriceCap winW : ℕ)
    (hGroupsLe : pl.ps.length ≤ groupsCap)
    (hJsLenLe : pl.js.length ≤ jsLenCap)
    (hJsRowFee : ∀ j ∈ pl.js, NarrowFieldPacketRequestsCm.rowFee j ≤ jsRowFeeCap)
    (hJsFrame : ∀ j ∈ pl.js, width j.packet ≤ jsFrameCap ∧ ∀ k', width (j.request k') ≤ jsFrameCap)
    (hOrdRowW : ∀ r ∈ rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ ordRowW)
    (hOrdFit : NarrowOrdinalPlanMountCm.fits ordM (accepted outsGrp).length rowsGrp)
    (hWalkPriceLe : NarrowFieldPlanWalkCm.price win pl.rs ≤ walkPriceCap)
    (hWinW : width win.tree ≤ winW)
    {fair : Stream} {word tail : List Bool} {out : List Cell}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (NarrowOrderedGroupReaderCm.reader rh cg (NarrowPacketGroupedPassCm.bulk k) pl.ps).read word =
      some (out, tail)) :
    let cap := scheduledCap N k
    let b := BandLowerDependenciesCm.bounds lo hi
    let rs := canonShellList (N := N) (accepted outsGrp) m lo hi win.rational win.upper
      (parent win k) (span win k) (maxFields * cap) (NarrowPacketGroupedPassCm.bulk k) out
    let shellM := shellFrameRoomCap (decodedArchiveRoom N L) lo.size hi.size
    let passCap := fieldShellPassCap N lo hi (NarrowPacketGroupedPassCm.bulk k) cap L Cbound rawBound
      groupsCap maxFields jsLenCap jsRowFeeCap jsFrameCap
      rowsGrp.length (accepted outsGrp).length ordRowW ordM walkPriceCap
    ∃ (used : List Bool) (work : ℕ),
      word = used ++ tail ∧
      Draw.Covers fair 0 used ∧
      work ≤ shellWindowNextCap winW cap ((maxFields * cap) * (shellM + 1)) passCap ∧
      (NarrowShellWindowQueueCm.lapKind k).Exec
        (NarrowShellWindowQueueCm.place s b cap (win :: ws) prior)
        (NarrowShellWindowQueueCm.place s b cap ws (batch BandShellRequestsCm.input (rs.filterMap id) ++ prior))
        used work ∧
      (rs.filterMap id).length ≤ maxFields * cap ∧
      (∀ r ∈ rs.filterMap id, width r.archive.tree ≤ decodedArchiveRoom N L) ∧
      ∀ r ∈ rs.filterMap id,
        ValidShellReq (N := N) (accepted outsGrp) m lo hi win.rational win.upper
          (parent win k) (span win k) (NarrowPacketGroupedPassCm.bulk k) r ∧
        StripOrigin (N := N) (accepted outsGrp) win.height (parent win k) (span win k) r.archive := by
  intro cap b rs shellM passCap
  obtain ⟨used, wPass, finished, hWordEq, hFair, hPassLe, hPass, hOut, hSetup, hLim, hClean, hLen, hTreeW, hValid⟩ :=
    fieldShellPass_of_read_bounded (lo := lo) (hi := hi) rh cg k s win outsGrp rowsGrp hTypedGrp hAccLen
      hArchive pl hFieldsLe groupsCap jsLenCap jsRowFeeCap jsFrameCap ordRowW ordM walkPriceCap
      hGroupsLe hJsLenLe hJsRowFee hJsFrame hOrdRowW hOrdFit hWalkPriceLe hCov hRead
  have hShellM : NarrowPacketShellPassCm.fits lo hi shellM rs :=
    shellFrameRoomCap_fits lo hi rs le_rfl le_rfl hTreeW
      (fun r hr => ⟨(hValid r hr).1.loEq, (hValid r hr).1.hiEq⟩)
  have hNewLen : (batch BandShellRequestsCm.input (rs.filterMap id)).length ≤ (maxFields * cap) * (shellM + 1) := by
    have hEach : ∀ r ∈ rs.filterMap id, width (BandShellRequestsCm.input r) ≤ shellM := by
      intro r hr
      obtain ⟨o, ho, hId⟩ := List.mem_filterMap.mp hr
      cases o with
      | none => cases hId
      | some q =>
        simp only [id_eq, Option.some.injEq] at hId; subst hId
        have hKept := (hShellM (some q) ho).2.2.2.1
        change (Packing.segment (BandShellRequestsCm.input q)).length ≤ shellM at hKept
        simp only [Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len] at hKept
        omega
    exact (Packing.batch_length BandShellRequestsCm.input _ hEach).trans (Nat.mul_le_mul_right _ hLen)
  have hCtxW : width (NarrowGroupFramesCm.context none cap) ≤ 4 * cap.size + 8 := by
    unfold NarrowGroupFramesCm.context
    simp only [Option.elim_none, TreeIO.pair_width, TreeIO.nil_width]
    have := BitTape.Genus.width_num cap; omega
  obtain ⟨work, hWorkLe, hLap⟩ := shellWindowNext_exec_bounded k ws prior
    (batch BandShellRequestsCm.input (rs.filterMap id)) hPass hOut hSetup hLim hClean
    hWinW hNewLen hPassLe (Nat.add_le_add (max_le_max hWinW hCtxW) hPassLe)
  exact ⟨used, work, hWordEq, hFair, hWorkLe, hLap, hLen, hTreeW, hValid⟩

/-- Bounded multi-window `NarrowShellWindowQueueCm.block.Exec` directly from `sourceWindowsReader`! -/
theorem sourceWindows_block_exec_bounded
    {N nGrp m L Csrc rawSrc lo hi maxFields : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (outsGrp : List (Outcome N (Accepted nGrp))) (rowsGrp : List T)
    (hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp)
    (hAccLen : (accepted outsGrp).length = m + 1)
    (hArchive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw))
    {ws : List Window}
    {srcPlans : List (List (@Plan N entry (scheduledCap N .source) L Csrc rawSrc))}
    (groupsCap jsLenCap jsRowFeeCap jsFrameCap ordRowW ordM walkPriceCap winW : ℕ)
    (hOrdRowW : ∀ r ∈ rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ ordRowW)
    (hOrdFit : NarrowOrdinalPlanMountCm.fits ordM (accepted outsGrp).length rowsGrp)
    (hPerWin : List.Forall₂ (fun w ps =>
      ∃ pl : ShiftedWindowPlan N m (accepted outsGrp) s w .source L Csrc rawSrc,
        pl.ps = ps ∧
        (joined (pl.ps.map Plan.group)).length ≤ maxFields ∧
        pl.ps.length ≤ groupsCap ∧ pl.js.length ≤ jsLenCap ∧
        (∀ j ∈ pl.js, NarrowFieldPacketRequestsCm.rowFee j ≤ jsRowFeeCap) ∧
        (∀ j ∈ pl.js, width j.packet ≤ jsFrameCap ∧ ∀ k', width (j.request k') ≤ jsFrameCap) ∧
        NarrowFieldPlanWalkCm.price w pl.rs ≤ walkPriceCap ∧
        width w.tree ≤ winW)
      ws srcPlans)
    {fair : Stream} {word tail : List Bool} {srcLists : List (List Cell)}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (sourceWindowsReader rh cg srcPlans).read word = some (srcLists, tail)) :
    let cap := scheduledCap N .source
    let b := BandLowerDependenciesCm.bounds lo hi
    let allReqs := decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws srcLists
    let shellM := shellFrameRoomCap (decodedArchiveRoom N L) lo.size hi.size
    let passCap := fieldShellPassCap N lo hi false cap L Csrc rawSrc
      groupsCap maxFields jsLenCap jsRowFeeCap jsFrameCap
      rowsGrp.length (accepted outsGrp).length ordRowW ordM walkPriceCap
    let lapCap := shellWindowNextCap winW cap ((maxFields * cap) * (shellM + 1)) passCap
    ∃ (used : List Bool) (work : ℕ),
      word = used ++ tail ∧
      Draw.Covers fair 0 used ∧
      work ≤ ws.length * (lapCap + 2) + 1 ∧
      NarrowShellWindowQueueCm.block.Exec
        (NarrowShellWindowQueueCm.place s b cap ws [])
        (NarrowShellWindowQueueCm.place s b cap [] (batch BandShellRequestsCm.input allReqs))
        used work ∧
      allReqs.length ≤ ws.length * maxFields * cap ∧
      (∀ r ∈ allReqs, width r.archive.tree ≤ decodedArchiveRoom N L) ∧
      ∀ r ∈ allReqs, ∃ w ∈ ws,
        w.prime.Prime ∧
        ValidShellReq (N := N) (accepted outsGrp) m lo hi w.rational w.upper w.prime w.sourceSpan false r ∧
        StripOrigin (N := N) (accepted outsGrp) w.height w.prime w.sourceSpan r.archive := by
  intro cap b allReqs shellM passCap lapCap
  suffices hTravel :
      ∀ (prior : List Cell),
      ∃ (used : List Bool) (work : ℕ),
        word = used ++ tail ∧
        Draw.Covers fair 0 used ∧
        work ≤ ws.length * (lapCap + 2) ∧
        NarrowShellWindowQueueCm.lap.Travel NarrowShellWindowQueueCm.windowsAt
          (NarrowShellWindowQueueCm.place s b cap ws prior)
          (NarrowShellWindowQueueCm.place s b cap [] (batch BandShellRequestsCm.input allReqs ++ prior))
          used work ∧
        allReqs.length ≤ ws.length * maxFields * cap ∧
        (∀ r ∈ allReqs, width r.archive.tree ≤ decodedArchiveRoom N L) ∧
        ∀ r ∈ allReqs, ∃ w ∈ ws,
          w.prime.Prime ∧
          ValidShellReq (N := N) (accepted outsGrp) m lo hi w.rational w.upper w.prime w.sourceSpan false r ∧
          StripOrigin (N := N) (accepted outsGrp) w.height w.prime w.sourceSpan r.archive by
    obtain ⟨used, work, hW, hC, hLe, hTr, hLen, hTW, hVal⟩ := hTravel []
    rw [List.append_nil] at hTr
    exact ⟨used, work + 1, hW, hC, by omega, hTr.exit rfl, hLen, hTW, hVal⟩
  intro prior
  induction hPerWin generalizing fair word tail srcLists prior with
  | nil =>
    simp only [sourceWindowsReader, Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    exact ⟨[], 0, rfl, trivial, Nat.zero_le _, Draw.Runs.refl _ _, Nat.zero_le _,
      (by intro r hr; change r ∈ ([] : List Request) at hr; cases hr),
      (by intro r hr; change r ∈ ([] : List Request) at hr; cases hr)⟩
  | @cons w ps ws rest hHead hTail ih =>
    obtain ⟨pl, rfl, hFieldsLe, hGroups, hJsLen, hJsRowFee, hJsFrame, hWalkPrice, hWinW⟩ := hHead
    simp only [sourceWindowsReader, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨hdOut, mid1, hHdRead, tlOuts, mid2, hTlRead, hDone⟩ := hRead
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨rfl, rfl⟩ := hDone
    obtain ⟨used1, wLap1, hWordEq1, hFair1, hLap1Le, hLap1, hLen1, hTreeW1, hValid1⟩ :=
      lapKind_exec_of_read_bounded (lo := lo) (hi := hi) rh cg .source s w ws prior outsGrp rowsGrp
        hTypedGrp hAccLen hArchive pl hFieldsLe
        groupsCap jsLenCap jsRowFeeCap jsFrameCap ordRowW ordM walkPriceCap winW
        hGroups hJsLen hJsRowFee hJsFrame hOrdRowW hOrdFit
        hWalkPrice hWinW hCov hHdRead
    have hCovMid : Draw.Covers (Fair.drop used1.length fair) 0 mid1 := by
      rw [hWordEq1] at hCov
      exact (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero, Nat.zero_add] using (Draw.covers_append.mp hCov).2)
    let rsHd := (canonShellList (N := N) (accepted outsGrp) m lo hi w.rational w.upper
      (parent w .source) (span w .source) (maxFields * cap) false hdOut).filterMap id
    have hStep1 := hLap1.travel (i := NarrowShellWindowQueueCm.windowsAt) (by
      change CorrectedBandTargetQueueCm.queue (w :: ws) ≠ []
      simp [CorrectedBandTargetQueueCm.queue, batch, Packing.segment])
    obtain ⟨used2, wTail, hMidEq, hFair2, hTailLe, hTr2, hLen2, hTreeW2, hValid2⟩ :=
      ih hCovMid hTlRead (batch BandShellRequestsCm.input rsHd ++ prior)
    refine ⟨used1 ++ used2, (wLap1 + 2) + wTail, by rw [hWordEq1, hMidEq, List.append_assoc], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Draw.covers_append.mpr ⟨hFair1, ?_⟩
      simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp hFair2
    · have hLap1Le' : wLap1 ≤ lapCap := hLap1Le
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have hTrAll := hStep1.trans hTr2
      have hBatchApp : batch BandShellRequestsCm.input
          (decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++ rsHd) ++ prior =
          batch BandShellRequestsCm.input
            (decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts) ++
            (batch BandShellRequestsCm.input rsHd ++ prior) := by
        simp [batch, List.flatMap_append, List.append_assoc]
      change NarrowShellWindowQueueCm.lap.Travel NarrowShellWindowQueueCm.windowsAt _
        (NarrowShellWindowQueueCm.place s b cap []
          (batch BandShellRequestsCm.input
            (decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++ rsHd) ++ prior))
        (used1 ++ used2) _
      rw [hBatchApp]
      simpa only [NarrowShellWindowQueueCm.lap, Nat.add_assoc] using hTrAll
    · have hLen1' : rsHd.length ≤ maxFields * cap := hLen1
      change (decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++ rsHd).length ≤
        (w :: ws).length * maxFields * cap
      rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      omega
    · intro r hr
      change r ∈ decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++ rsHd at hr
      rcases List.mem_append.mp hr with hTl | hHd
      · exact hTreeW2 r hTl
      · exact hTreeW1 r hHd
    · intro r hr
      change r ∈ decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++ rsHd at hr
      rcases List.mem_append.mp hr with hTl | hHd
      · obtain ⟨w', hw', hp', hv, ho⟩ := hValid2 r hTl
        exact ⟨w', List.mem_cons_of_mem _ hw', hp', hv, ho⟩
      · exact ⟨w, List.mem_cons_self, pl.wPrime, hValid1 r hHd⟩

/-- Closed-form upper bound on `NarrowBandShellsCm.block.Exec` work. -/
@[expose] def bandShellsCap (srcCap bulkCap bulkWinW srcRowsLen srcBlockWorkCap evWorkCap odWorkCap : ℕ) : ℕ :=
  let srcCtxLen := 4 * srcCap.size + 8
  let blkCtxLen := 4 * bulkCap.size + 8
  let bulkWinLen := bulkWinW + 1
  (srcBlockWorkCap + 1 + ((4 * srcRowsLen + 7) + 1 + ((srcCtxLen + 2) + 1 + (3 * blkCtxLen + 4)))) + 1 +
    ((3 * bulkWinLen + 4 + 1 + evWorkCap) + 1 + (3 * bulkWinLen + 4 + 1 + odWorkCap) + 2)

theorem bandShells_exec_bounded {s : Store FreshSetupEntryCm.Tape Cell} {b : T} {sourceCap cap : ℕ}
    {ws : List Window} {rows ev od : List Cell} {fair : Stream} {first second third : List Bool}
    (bulk : Window)
    {wSrc workEven workOdd : ℕ}
    (srcBlockRun : NarrowShellWindowQueueCm.block.Exec
      (NarrowShellWindowQueueCm.place s b sourceCap ws [])
      (NarrowShellWindowQueueCm.place s b sourceCap [] rows) first wSrc)
    (firstFair : Draw.Covers fair 0 first)
    (evenRun : (NarrowShellWindowQueueCm.lapKind .evenBulk).Exec
      (NarrowShellWindowQueueCm.place s b cap [bulk] [])
      (NarrowShellWindowQueueCm.place s b cap [] (ev ++ [])) second workEven)
    (oddRun : (NarrowShellWindowQueueCm.lapKind .oddBulk).Exec
      (NarrowShellWindowQueueCm.place s b cap [bulk] (ev ++ []))
      (NarrowShellWindowQueueCm.place s b cap [] (od ++ (ev ++ []))) third workOdd)
    (secondFair : Draw.Covers (Fair.drop first.length fair) 0 second)
    (thirdFair : Draw.Covers (Fair.drop (first ++ second).length fair) 0 third)
    {bulkWinW srcRowsCap wSrcCap wEvCap wOdCap : ℕ}
    (hBulkW : width bulk.tree ≤ bulkWinW)
    (hSrcRows : rows.length ≤ srcRowsCap)
    (hWSrc : wSrc ≤ wSrcCap) (hWEv : workEven ≤ wEvCap) (hWOd : workOdd ≤ wOdCap) :
    ∃ work, work ≤ bandShellsCap sourceCap cap bulkWinW srcRowsCap wSrcCap wEvCap wOdCap ∧
      NarrowBandShellsCm.block.Exec
        (NarrowBandShellsCm.start s b sourceCap cap ws (some bulk))
        (NarrowBandShellsCm.done s b cap (some bulk) rows (od ++ ev))
        (first ++ (second ++ third)) work ∧
      Draw.Covers fair 0 (first ++ (second ++ third)) := by
  let seed := NarrowBandShellsCm.window (some bulk)
  let stored := NarrowBandShellsCm.bank (NarrowShellWindowQueueCm.place s b sourceCap [] rows) [] seed (NarrowBandShellsCm.context cap)
  let separated := NarrowBandShellsCm.bank (NarrowShellWindowQueueCm.place s b sourceCap [] []) rows seed (NarrowBandShellsCm.context cap)
  let erased := NarrowBandShellsCm.bank
    (NarrowShellWindowQueueCm.bank (NarrowShellWindowQueueCm.blankWorker s b) [] [] [])
    rows seed (NarrowBandShellsCm.context cap)
  let ready := NarrowBandShellsCm.done s b cap (some bulk) rows []
  have storedRun := source.drawRun srcBlockRun
    (m := NarrowBandShellsCm.start s b sourceCap cap ws (some bulk)) (s := stored)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | e) off
      · cases (off.symm.trans (source.forward i (.inl i) rfl))
      · cases e <;> rfl)
  have saved : save.Exec stored separated (4 * rows.length + 7) :=
    Block.move_exec (m := stored) (s := separated) (a := rows)
      NarrowBandShellsCm.bulkAt NarrowBandShellsCm.sourceAt (by nofun) rfl rfl rfl rfl (by
      rintro ((p | i) | q) x y
      · rfl
      · cases i <;> first | rfl | exact (x rfl).elim
      · cases q <;> first | rfl | exact (y rfl).elim)
  have clean : (Block.clear (.inl NarrowShellWindowQueueCm.capAt : NarrowBandShellsCm.Tape)).Exec
      separated erased ((NarrowBandShellsCm.context sourceCap).length + 2) :=
    Block.clear_exec (m := separated) (s := erased) (a := NarrowBandShellsCm.context sourceCap) _ rfl rfl (by
      rintro ((p | i) | q) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases q <;> rfl)
  have install : (Block.copy NarrowBandShellsCm.bulkCapAt (.inl NarrowShellWindowQueueCm.capAt) (by nofun)).Exec
      erased ready (3 * (NarrowBandShellsCm.context cap).length + 4) :=
    Block.copy_exec (m := erased) (s := ready) (a := NarrowBandShellsCm.context cap)
      NarrowBandShellsCm.bulkCapAt (.inl NarrowShellWindowQueueCm.capAt) (by nofun) rfl rfl rfl (by
      rintro ((p | i) | q) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases q <;> rfl)
  have sourcesRun := storedRun.seq (saved.seq (clean.seq install)).draw
  have a := parity .evenBulk bulk rows [] ev evenRun
  have c := parity .oddBulk bulk rows (ev ++ []) od oddRun
  have good : accept (peek (NarrowBandShellsCm.done s b cap (some bulk) rows [])) = true := by
    change (CorrectedBandTargetQueueCm.queue [bulk]).head?.isSome = true
    simp [CorrectedBandTargetQueueCm.queue, batch, Packing.segment]
  have bulkRun := Draw.Block.choose_yes (cond := accept) (D := idle) good (a.seq c)
  have middle : Draw.Covers fair (0 + first.length) second := by
    simpa only [Nat.zero_add, Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp secondFair)
  have endFair : Draw.Covers fair (0 + (first ++ second).length) third := by
    simpa only [Nat.zero_add, Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp thirdFair)
  have fairBoth := Draw.covers_append.mpr ⟨Draw.covers_append.mpr ⟨firstFair, middle⟩, endFair⟩
  have hAll := sourcesRun.seq bulkRun
  refine ⟨_, ?_, (by simpa only [NarrowBandShellsCm.block, sources, rearm, even, odd, List.append_nil] using hAll),
    (by simpa only [List.append_assoc] using fairBoth)⟩
  have hCtxSrc : (NarrowBandShellsCm.context sourceCap).length ≤ 4 * sourceCap.size + 8 := by
    unfold NarrowBandShellsCm.context NarrowGroupFramesCm.context
    rw [TreeIO.tape_len]; simp only [Option.elim_none, TreeIO.pair_width, TreeIO.nil_width]
    have := BitTape.Genus.width_num sourceCap; omega
  have hCtxBlk : (NarrowBandShellsCm.context cap).length ≤ 4 * cap.size + 8 := by
    unfold NarrowBandShellsCm.context NarrowGroupFramesCm.context
    rw [TreeIO.tape_len]; simp only [Option.elim_none, TreeIO.pair_width, TreeIO.nil_width]
    have := BitTape.Genus.width_num cap; omega
  have hWinLen : (NarrowBandShellsCm.window (some bulk)).length ≤ bulkWinW + 1 := by
    unfold NarrowBandShellsCm.window CorrectedBandTargetQueueCm.queue
    simp only [Option.elim_some, batch, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]
    omega
  unfold bandShellsCap
  dsimp only
  omega

end WindowQueueAndBandShells


/-! ### Section 4. Bounded `NarrowHistoryProducerCm` / `NarrowOddHistoryCallbackCm.prefix` -/

section ProducerPrefixBounded
open NarrowHistoryShellMountCm (select)
open private core preserve from NarrowHistoryShellMountCm

private theorem select_fromSlot_none_step (p : NarrowHistoryShellMountCm.Tape)
    (h1 : ∀ pS, p ≠ .inl (.inl (NarrowHistoryDensePortsCm.historySetup pS)))
    (h2 : p ≠ .inl NarrowHistoryBulkInputCm.ordinaryAt)
    (h3 : p ≠ .inl NarrowHistoryBulkInputCm.sourceAt)
    (h4 : ∀ q, p ≠ .inr q) :
    select.fromSlot p = none := by
  cases h : select.fromSlot p with
  | none => rfl
  | some q =>
    have hb := Option.some.inj (select.backward p q h)
    rcases q with (((((((a | b) | c) | d) | e) | f) | g) | j)
    · exact (h1 a hb.symm).elim
    · exact (h4 _ hb.symm).elim
    · exact (h4 _ hb.symm).elim
    · exact (h4 _ hb.symm).elim
    · exact (h4 _ hb.symm).elim
    · exact (h4 _ hb.symm).elim
    · cases g with
      | output => exact (h2 hb.symm).elim
      | windows => exact (h4 _ hb.symm).elim
      | cap => exact (h4 _ hb.symm).elim
    · cases j with
      | source => exact (h3 hb.symm).elim
      | bulkWindow => exact (h4 _ hb.symm).elim
      | bulkCap => exact (h4 _ hb.symm).elim

/-- Closed-form upper bound on `(NarrowOddHistoryCallbackCm.prefix NarrowHistoryProducerCm.fixedBlock).Exec` work. -/
@[expose] def producerPrefixCap (N headerW bandW prepWork winQueueLen shellWork ticketWork : ℕ) : ℕ :=
  let copyWork := 3 * winQueueLen + 4
  let loadWork := capsMountCap N headerW + 1 + bandWireMountCap bandW + 1 + widthMountCap N headerW
  let roomCap := copyWork + 1 + loadWork + 1 + shellWork
  prepWork + 1 + (((copyWork + 1 + loadWork) + 1 + shellWork) + 1 + (ticketWork + 1 + (roomCap + 1)))

theorem producerPrefix_exec_bounded
    {N nGrp QGrp rGrp : ℕ} (pos : 0 < N) (seedGrp : T)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (bandJob : Job) (remJobs : List Job)
    (main : List (Record N)) (past front : List Public)
    (firstKeys laterKeys provenance : List Cell) (beforeMiss : Bool)
    (firstLo firstHi : ℕ)
    (hMainRead : seed CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (hHeader : s CompactSourcePlanCm.headerPort =
      tape (CompactSourceArchivePlanCm.savedHeader N nGrp QGrp rGrp seedGrp))
    (headerW bandW : ℕ)
    (hHdrW : width (CompactSourceArchivePlanCm.savedHeader N nGrp QGrp rGrp seedGrp) ≤ headerW)
    (hBandW : width bandJob.band.tree ≤ bandW)
    (ordReports : List BulkMarkedReportBatchCm.Report)
    (srcReports : List NarrowSourceTicketBatchCm.Report)
    (MOrdT : ℕ)
    (hSrcTicketFits : ∀ r ∈ srcReports,
      r.w = NarrowHistoryWidthMountCm.width N ∧
      NarrowSourceTicketBatchCm.visits r ≤ MOrdT ∧
      width (BandShellRequestsCm.input r.shell) ≤ MOrdT ∧
      width (num (NarrowHistoryWidthMountCm.width N)) ≤ MOrdT ∧
      (NarrowSourceTicketBatchCm.output r).length ≤ MOrdT)
    {ev od : List Cell} {fair : Stream} {cSrc cEv cOd : List Bool} {wShell : ℕ}
    (hOdEv : od ++ ev = batch BulkMarkedReportBatchCm.input ordReports)
    (hShellRun :
      let req := HistoryOpenedBandCm.requests bandJob main past front
      let ps := BandDemandTargetMountCm.keys req
      NarrowBandShellsCm.block.Exec
        (NarrowBandShellsCm.start s (NarrowBandContextWireCm.limits bandJob.band)
          (NarrowScheduledCapsCm.sourceCap N) (NarrowScheduledCapsCm.bulkCap N)
          (BandTargetWindowFramesCm.windows bandJob.band ps) (some (NarrowBandContextWireCm.bulk bandJob.band)))
        (NarrowBandShellsCm.done s (NarrowBandContextWireCm.limits bandJob.band)
          (NarrowScheduledCapsCm.bulkCap N) (some (NarrowBandContextWireCm.bulk bandJob.band))
          (batch (fun r => BandShellRequestsCm.input r.shell) srcReports) (od ++ ev))
        (cSrc ++ (cEv ++ cOd)) wShell)
    (hFair : Draw.Covers fair 0 (cSrc ++ (cEv ++ cOd))) :
    let raw := HistoryOpenedBandCm.state seed c s is bandJob remJobs past front firstKeys laterKeys provenance beforeMiss
    let before := HistoryDemandEmitCm.surveyState raw [] []
    let info := HistoryOpenedBandCm.metadata bandJob main past front
    let req := HistoryOpenedBandCm.requests bandJob main past front
    let w := AnchorBandBody.codeWidth req
    let ps := BandDemandTargetMountCm.keys req
    let latest := HistoryDemandEmitCm.install raw (tape (num info.u)) (Emit.stream info.u req 0)
    let q := BandDemandTargetMountCm.bank (HistoryOpenedBandCm.cascade c bandJob main past front)
      (CorrectedBandTargetQueueCm.input s is (BandTargetWindowFramesCm.windows bandJob.band ps) [])
      (BandTargetWindowFramesCm.suffix bandJob.band) [] []
    let hAfterHist := HistoryBandTargetsCm.withQueue (HistoryDemandEmitCm.surveyState latest [] []) q
    let fullBulk := NarrowBulkJoinInputCm.before (NarrowHistoryWidthMountCm.width N) ordReports
      (srcReports.map NarrowSourceTicketBatchCm.Report.shell) []
    let M := Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap bandJob firstLo firstHi main past front
    let MReq := Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band req
    let prepWork := NarrowHistoryDenseSearchCm.dispatchPrice
      (HistoryOpenedBandCm.dispatchFee bandJob firstLo firstHi M main past front)
      w MReq (BandTargetWindowFramesCm.windows bandJob.band ps)
    let winQueueLen := (CorrectedBandTargetQueueCm.queue (BandTargetWindowFramesCm.windows bandJob.band ps)).length
    let ticketWork := NarrowBulkJoinInputCm.price (NarrowHistoryWidthMountCm.width N) MOrdT srcReports
    ∃ prefixWork,
      prefixWork ≤ producerPrefixCap N headerW bandW prepWork winQueueLen wShell ticketWork ∧
      (NarrowOddHistoryCallbackCm.prefix NarrowHistoryProducerCm.fixedBlock).Exec
        (Block.fill NarrowHistoryDensePortsCm.Scratch before)
        (NarrowHistoryDenseSearchCm.armed hAfterHist s fullBulk w ps [] laterKeys beforeMiss)
        (cSrc ++ (cEv ++ cOd)) prefixWork ∧
      Draw.Covers fair 0 (cSrc ++ (cEv ++ cOd)) := by
  intro raw before info req w ps latest q hAfterHist fullBulk M MReq prepWork winQueueLen ticketWork
  have hDFits := Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap_fits bandJob firstLo firstHi main past front
  have hHistRun := HistoryOpenedBandCm.run seed c s is bandJob remJobs main past front
    firstKeys laterKeys provenance beforeMiss firstLo firstHi M hMainRead
    hDFits.1 hDFits.2.1 hDFits.2.2.1 hDFits.2.2.2
  have hAlign : info.u = w := by
    change Emit.space (main.length + (past ++ front).length) (Survey.largest req) =
      Emit.space req.length (Survey.largest req)
    simp [req, HistoryOpenedBandCm.requests, HistoryDemandNumberedCm.requests,
      CorrectedPublicLowerDemandCm.requests]
  have hPorts := NarrowBandWindowRequestMountCm.exact_history (HistoryDemandEmitCm.surveyState latest [] []) q
  have hWinActual : hAfterHist NarrowHistoryDensePortsCm.historyWindows =
      CorrectedBandTargetQueueCm.queue (BandTargetWindowFramesCm.windows bandJob.band ps) := hPorts.1
  have hWidthActual : hAfterHist NarrowBandWindowRequestMountCm.widthAt = tape (num w) := by
    refine hPorts.2.trans ?_; change tape (num info.u) = tape (num w); rw [hAlign]
  have hPrep := NarrowHistoryDenseSearchCm.prepared before hAfterHist s bandJob.band req [] laterKeys beforeMiss
    (HistoryOpenedBandCm.dispatchFee bandJob firstLo firstHi M main past front)
    MReq hHistRun hWinActual hWidthActual
    (Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap_fits bandJob.band req)
  let base0 := NarrowHistoryDenseSearchCm.armed hAfterHist s NarrowHistoryDenseSearchCm.emptyBulk w ps [] laterKeys beforeMiss
  let m0 := Block.fill NarrowHistoryShellMountCm.Band base0
  have hCopyWin := ReachedNarrowCRTHistoryPublicCm.copied_run m0 rfl
  let mCopied := ReachedNarrowCRTHistoryPublicCm.copied m0
  have hHeaderAt : mCopied NarrowHistoryCapsMountCm.headerAt =
      tape (CompactSourceArchivePlanCm.savedHeader N nGrp QGrp rGrp seedGrp) := by
    have hne : NarrowHistoryCapsMountCm.headerAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]; exact hHeader
  have hSrcFree : mCopied NarrowHistoryCapsMountCm.sourceAt = [] := by
    have hne : NarrowHistoryCapsMountCm.sourceAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]; rfl
  have hBlkFree : mCopied NarrowHistoryCapsMountCm.bulkAt = [] := by
    have hne : NarrowHistoryCapsMountCm.bulkAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]; rfl
  have hBandAt : NarrowHistoryCapsMountCm.placed mCopied N true true NarrowHistoryBandWireMountCm.bandAt =
      BandTargetWindowFramesCm.suffix bandJob.band := by
    have hne1 : NarrowHistoryBandWireMountCm.bandAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
    have hne2 : NarrowHistoryBandWireMountCm.bandAt ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
    have hne3 : NarrowHistoryBandWireMountCm.bandAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [NarrowHistoryCapsMountCm.placed, hne1, hne2, and_false, ite_false,
      mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne3]; rfl
  have hLimFree : NarrowHistoryCapsMountCm.placed mCopied N true true NarrowHistoryBandWireMountCm.limitsAt = [] := by
    have hne1 : NarrowHistoryBandWireMountCm.limitsAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
    have hne2 : NarrowHistoryBandWireMountCm.limitsAt ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
    have hne3 : NarrowHistoryBandWireMountCm.limitsAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [NarrowHistoryCapsMountCm.placed, hne1, hne2, and_false, ite_false,
      mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne3]; rfl
  have hBulkWinFree : NarrowHistoryCapsMountCm.placed mCopied N true true NarrowHistoryBandWireMountCm.bulkAt = [] := by
    have hne1 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
    have hne2 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
    have hne3 : NarrowHistoryBandWireMountCm.bulkAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [NarrowHistoryCapsMountCm.placed, hne1, hne2, and_false, ite_false,
      mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne3]; rfl
  have hWidthFree : mCopied NarrowHistoryWidthMountCm.numericAt = [] := by
    have hne : NarrowHistoryWidthMountCm.numericAt ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
    simp only [mCopied, ReachedNarrowCRTHistoryPublicCm.copied, hne, ite_false]; rfl
  -- Bounded `load`: `capsMount_exec_bounded` + `bandWireMount_exec_bounded` + `widthMount_exec_bounded`!
  obtain ⟨wCaps, hWCapsLe, hCapsRun⟩ := capsMount_exec_bounded mCopied N nGrp QGrp rGrp seedGrp pos
    hHeaderAt hSrcFree hBlkFree hHdrW
  obtain ⟨wWire, hWWireLe, hWireRun⟩ := bandWireMount_exec_bounded
    (NarrowHistoryCapsMountCm.placed mCopied N true true) bandJob.band hBandAt hLimFree hBulkWinFree hBandW
  let readyPre := NarrowHistoryBandWireMountCm.placed
    (NarrowHistoryCapsMountCm.placed mCopied N true true) bandJob.band true
  have hOrigHdr : readyPre NarrowHistoryCapsMountCm.headerAt =
      tape (CompactSourceArchivePlanCm.savedHeader N nGrp QGrp rGrp seedGrp) := by
    simpa [readyPre, NarrowHistoryBandWireMountCm.placed, NarrowHistoryCapsMountCm.placed,
      show NarrowHistoryCapsMountCm.headerAt ≠ NarrowHistoryBandWireMountCm.limitsAt by nofun,
      show NarrowHistoryCapsMountCm.headerAt ≠ NarrowHistoryBandWireMountCm.bulkAt by nofun,
      show NarrowHistoryCapsMountCm.headerAt ≠ NarrowHistoryCapsMountCm.sourceAt by nofun,
      show NarrowHistoryCapsMountCm.headerAt ≠ NarrowHistoryCapsMountCm.bulkAt by nofun] using hHeaderAt
  have hOrigBlank : readyPre NarrowHistoryWidthMountCm.numericAt = [] := by
    simpa [readyPre, NarrowHistoryBandWireMountCm.placed, NarrowHistoryCapsMountCm.placed,
      show NarrowHistoryWidthMountCm.numericAt ≠ NarrowHistoryBandWireMountCm.limitsAt by nofun,
      show NarrowHistoryWidthMountCm.numericAt ≠ NarrowHistoryBandWireMountCm.bulkAt by nofun,
      show NarrowHistoryWidthMountCm.numericAt ≠ NarrowHistoryCapsMountCm.sourceAt by nofun,
      show NarrowHistoryWidthMountCm.numericAt ≠ NarrowHistoryCapsMountCm.bulkAt by nofun] using hWidthFree
  obtain ⟨wWid, hWWidLe, hWidRun⟩ := widthMount_exec_bounded readyPre N nGrp QGrp rGrp headerW seedGrp
    hOrigHdr hHdrW hOrigBlank
  have hLoadRun : (NarrowHistoryProducerCm.load NarrowHistoryWidthMountCm.block).Exec
      mCopied (NarrowHistoryWidthMountCm.placed readyPre N) (wCaps + 1 + wWire + 1 + wWid) :=
    (hCapsRun.seq hWireRun).seq hWidRun
  let ready0 := NarrowHistoryWidthMountCm.placed readyPre N
  let shellStart := NarrowBandShellsCm.start s (NarrowBandContextWireCm.limits bandJob.band)
    (NarrowScheduledCapsCm.sourceCap N) (NarrowScheduledCapsCm.bulkCap N)
    (BandTargetWindowFramesCm.windows bandJob.band ps) (some (NarrowBandContextWireCm.bulk bandJob.band))
  let shellDone := NarrowBandShellsCm.done s (NarrowBandContextWireCm.limits bandJob.band)
    (NarrowScheduledCapsCm.bulkCap N) (some (NarrowBandContextWireCm.bulk bandJob.band))
    (batch (fun r => BandShellRequestsCm.input r.shell) srcReports) (od ++ ev)
  have hProjEq : ReachedNarrowCRTHistoryPublicCm.project ready0 = shellStart := by
    funext p
    unfold ReachedNarrowCRTHistoryPublicCm.project ready0 readyPre shellStart
    by_cases hpWin : p = .inl NarrowShellWindowQueueCm.windowsAt
    · subst hpWin
      have h1 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
      have h2 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
      have h3 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
      have h4 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
      have h5 : ReachedNarrowCRTHistoryPublicCm.windowOut ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
      simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
        NarrowHistoryCapsMountCm.placed, mCopied, ReachedNarrowCRTHistoryPublicCm.copied,
        show NarrowHistoryShellMountCm.port (.inl NarrowShellWindowQueueCm.windowsAt) =
          ReachedNarrowCRTHistoryPublicCm.windowOut from rfl,
        h1, h2, h3, h4, h5, and_false, ite_false, ite_true]
      exact hWinActual
    · by_cases hpLim : p = .inl (.inl (.inr (.inr (.inr .ctx))))
      · subst hpLim
        have h1 : NarrowHistoryBandWireMountCm.limitsAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
        simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
          show NarrowHistoryShellMountCm.port (.inl (.inl (.inr (.inr (.inr .ctx))))) =
            NarrowHistoryBandWireMountCm.limitsAt from rfl, h1, ite_false, ite_true]; rfl
      · by_cases hpBulkWin : p = NarrowBandShellsCm.bulkWindowAt
        · subst hpBulkWin
          have h1 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
          have h2 : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
          simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
            show NarrowHistoryShellMountCm.port NarrowBandShellsCm.bulkWindowAt =
              NarrowHistoryBandWireMountCm.bulkAt from rfl, h1, h2, and_self, ite_false, ite_true]; rfl
        · by_cases hpSrcCap : p = .inl NarrowShellWindowQueueCm.capAt
          · subst hpSrcCap
            have h1 : NarrowHistoryCapsMountCm.sourceAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
            have h2 : NarrowHistoryCapsMountCm.sourceAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
            have h3 : NarrowHistoryCapsMountCm.sourceAt ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
            simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
              NarrowHistoryCapsMountCm.placed,
              show NarrowHistoryShellMountCm.port (.inl NarrowShellWindowQueueCm.capAt) =
                NarrowHistoryCapsMountCm.sourceAt from rfl, h1, h2, h3, and_false, and_self, ite_false, ite_true]; rfl
          · by_cases hpBlkCap : p = NarrowBandShellsCm.bulkCapAt
            · subst hpBlkCap
              have h1 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryWidthMountCm.numericAt := by nofun
              have h2 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
              have h3 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
              have h4 : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
              simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
                NarrowHistoryCapsMountCm.placed,
                show NarrowHistoryShellMountCm.port NarrowBandShellsCm.bulkCapAt =
                  NarrowHistoryCapsMountCm.bulkAt from rfl, h1, h2, h3, h4, and_false, and_self, ite_false, ite_true]; rfl
            · have hPortInj : Function.Injective NarrowHistoryShellMountCm.port := by
                intro a b hab
                have h1 := select.forward a _ (congrArg some hab)
                have h2 := select.forward b _ rfl
                exact Option.some.inj (h1.symm.trans h2)
              have h1 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryWidthMountCm.numericAt := by
                intro h
                rcases p with (((((((a | b) | c) | d) | e) | f) | g) | j)
                all_goals try cases g
                all_goals try cases j
                all_goals simp [NarrowHistoryShellMountCm.port, NarrowHistoryWidthMountCm.numericAt,
                  NarrowHistoryBulkInputCm.numericAt, NarrowHistoryBulkInputCm.ordinaryAt,
                  NarrowHistoryBulkInputCm.sourceAt, NarrowHistoryBulkInputCm.bulkAt,
                  NarrowBulkJoinInputCm.widthSlot] at h
              have h2 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryBandWireMountCm.limitsAt := fun h => hpLim (hPortInj h)
              have h3 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryBandWireMountCm.bulkAt := fun h => hpBulkWin (hPortInj h)
              have h4 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryCapsMountCm.sourceAt := fun h => hpSrcCap (hPortInj h)
              have h5 : NarrowHistoryShellMountCm.port p ≠ NarrowHistoryCapsMountCm.bulkAt := fun h => hpBlkCap (hPortInj h)
              have h6 : NarrowHistoryShellMountCm.port p ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := fun h => hpWin (hPortInj h)
              simp only [NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
                NarrowHistoryCapsMountCm.placed, mCopied, ReachedNarrowCRTHistoryPublicCm.copied,
                h1, h2, h3, h4, h5, h6, and_false, ite_false]
              rcases p with (((((((pS | p1) | p2) | p3) | p4) | p5) | p6) | p7)
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rcases p5 with (p5 | (p5 | p5))
                · rfl
                · rfl
                · cases p5 with | ctx => exact (hpLim rfl).elim | _ => rfl
              · cases p6 with | windows => exact (hpWin rfl).elim | cap => exact (hpSrcCap rfl).elim | output => rfl
              · cases p7 with | bulkWindow => exact (hpBulkWin rfl).elim | bulkCap => exact (hpBlkCap rfl).elim | source => rfl
  have hShellRun' : NarrowBandShellsCm.block.Exec
      (ReachedNarrowCRTHistoryPublicCm.project ready0) shellDone (cSrc ++ (cEv ++ cOd)) wShell := by
    rw [hProjEq]; exact hShellRun
  have hPlanned := (ReachedNarrowCRTHistoryPublicCm.shells (a := ready0) (b := ready0)
    (fun _ _ => rfl) hShellRun').1
  let filled := ReachedNarrowCRTHistoryPublicCm.finished ready0 shellDone
  let baseBulk := NarrowBulkJoinInputCm.base
    (batch (fun r => BandShellRequestsCm.input r.shell) srcReports)
    (batch BulkMarkedReportBatchCm.input ordReports) [] [] [] (tape (num (NarrowHistoryWidthMountCm.width N)))
  let base1 := NarrowHistoryDenseSearchCm.armed hAfterHist s baseBulk w ps [] laterKeys beforeMiss
  have hBulkRun := NarrowHistoryBulkInputCm.reached hAfterHist s w (NarrowHistoryWidthMountCm.width N) MOrdT
    ps [] laterKeys beforeMiss ordReports srcReports [] hSrcTicketFits
  have hStored : ∀ i, filled (.inl i) = base1 i := by
    intro i
    by_cases hOrd : i = NarrowHistoryBulkInputCm.ordinaryAt
    · subst hOrd
      exact (ExpandedRadixRecoveryCm.overlay_at select ready0 shellDone
        (i := .inl (.inr .output)) (j := .inl NarrowHistoryBulkInputCm.ordinaryAt) rfl).trans hOdEv
    · by_cases hSrc : i = NarrowHistoryBulkInputCm.sourceAt
      · subst hSrc
        exact ExpandedRadixRecoveryCm.overlay_at select ready0 shellDone
          (i := .inr .source) (j := .inl NarrowHistoryBulkInputCm.sourceAt) rfl
      · by_cases hSetup : ∃ pS, i = .inl (NarrowHistoryDensePortsCm.historySetup pS)
        · obtain ⟨pS, rfl⟩ := hSetup
          exact ExpandedRadixRecoveryCm.overlay_at select ready0 shellDone
            (i := NarrowHistoryShellMountCm.fieldAt pS) (j := .inl (.inl (NarrowHistoryDensePortsCm.historySetup pS))) rfl
        · have hNone : select.fromSlot (.inl i) = none :=
            select_fromSlot_none_step (.inl i) (fun pS h => hSetup ⟨pS, Sum.inl.inj h⟩)
              (fun h => hOrd (Sum.inl.inj h)) (fun h => hSrc (Sum.inl.inj h)) (fun _ h => by cases h)
          have hOff := ExpandedRadixRecoveryCm.overlay_off select ready0 shellDone hNone
          change filled (.inl i) = base1 i
          rw [show filled (.inl i) = ready0 (.inl i) from hOff]
          by_cases hNum : i = NarrowHistoryBulkInputCm.numericAt
          · subst hNum
            have hW : ready0 (.inl NarrowHistoryBulkInputCm.numericAt) =
                tape (num (NarrowHistoryWidthMountCm.width N)) := by
              simp [ready0, NarrowHistoryWidthMountCm.placed, NarrowHistoryWidthMountCm.numericAt]
            exact hW
          · have h1 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryWidthMountCm.numericAt :=
              fun h => hNum (Sum.inl.inj h)
            have h2 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
            have h3 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
            have h4 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
            have h5 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ NarrowHistoryCapsMountCm.bulkAt := by nofun
            have h6 : (Sum.inl i : NarrowHistoryShellMountCm.Tape) ≠ ReachedNarrowCRTHistoryPublicCm.windowOut := by nofun
            simp only [ready0, readyPre, NarrowHistoryWidthMountCm.placed, NarrowHistoryBandWireMountCm.placed,
              NarrowHistoryCapsMountCm.placed, mCopied, ReachedNarrowCRTHistoryPublicCm.copied,
              h1, h2, h3, h4, h5, h6, and_false, ite_false]
            change base0 i = base1 i
            rcases i with (i | ((i | i) | i))
            · rfl
            · rcases i with (((p | p) | p) | p)
              · rcases p with ((p | p) | (p | p))
                · cases p with | src => exact (hOrd rfl).elim | _ => rfl
                · rcases p with (p | p)
                  · rfl
                  · cases p with | false => exact (hNum rfl).elim | true => rfl
                · cases p with | src => exact (hSrc rfl).elim | _ => rfl
                · rcases p with ((p | p) | (p | ⟨⟩)) <;> try (cases p <;> rfl)
                  rfl
              · rfl
              · rfl
              · rfl
            · rfl
            · rfl
  -- Explicit `NarrowHistoryShellMountCm.block` execution with `draw_block_exec_tape_len_le` sweep bound!
  have hPreShell := ((hCopyWin.seq hLoadRun).draw.seq hPlanned)
  have hRoom : ∀ i : NarrowHistoryShellMountCm.Band,
      (filled (.inr i)).length ≤ (3 * (m0 ReachedNarrowCRTHistoryPublicCm.windowIn).length + 4) +
        1 + (wCaps + 1 + wWire + 1 + wWid) + 1 + wShell := by
    intro i
    have hLen := draw_block_exec_tape_len_le _ hPreShell (.inr i)
    have hInitEmpty : (m0 (.inr i)).length = 0 := rfl
    change (ReachedNarrowCRTHistoryPublicCm.finished ready0 shellDone (.inr i)).length ≤ _
    omega
  let scratch : Store NarrowHistoryShellMountCm.Band Cell := fun p => filled (.inr p)
  let installed : Store NarrowHistoryShellMountCm.Tape Cell := Sum.elim
    (NarrowHistoryDenseSearchCm.armed hAfterHist s fullBulk w ps [] laterKeys beforeMiss) scratch
  have hCoreRun := core.subrun hBulkRun (m := filled) (s := installed) (fun i => (hStored i).symm) (fun _ => rfl) (by
    rintro (i | _) off
    · cases (off.symm.trans (core.forward i (.inl i) rfl))
    · rfl)
  let roomBnd := (3 * (m0 ReachedNarrowCRTHistoryPublicCm.windowIn).length + 4) +
      1 + (wCaps + 1 + wWire + 1 + wWid) + 1 + wShell
  have hWipe := Sweep.exec preserve installed roomBnd (by
    rintro (_ | i) off
    · cases off
    · exact hRoom i)
  have hShape : Sweep.retain preserve installed =
      Block.fill NarrowHistoryShellMountCm.Band
        (NarrowHistoryDenseSearchCm.armed hAfterHist s fullBulk w ps [] laterKeys beforeMiss) := by
    funext i; rcases i with i | i <;> rfl
  rw [hShape] at hWipe
  have hProd := BitTape.Private.hide_exec (by
    simpa only [NarrowHistoryShellMountCm.prepare, List.nil_append, List.append_nil] using
      hPreShell.seq (hCoreRun.seq hWipe).draw)
  refine ⟨_, ?_, by simpa only [NarrowOddHistoryCallbackCm.prefix, NarrowHistoryProducerCm.fixedBlock,
    NarrowHistoryProducerCm.block, NarrowHistoryShellMountCm.block, NarrowHistoryShellMountCm.prepare,
    List.nil_append] using hPrep.draw.seq hProd, hFair⟩
  have hWinLenEq : (m0 ReachedNarrowCRTHistoryPublicCm.windowIn).length = winQueueLen := by
    change (hAfterHist NarrowHistoryDensePortsCm.historyWindows).length = _
    rw [hWinActual]
  unfold producerPrefixCap roomBnd
  dsimp only [prepWork, w, ps]
  rw [hWinLenEq]
  omega

end ProducerPrefixBounded

/-! ### Section 5. Bounded `NarrowOddOrdinarySupplyCm`, `NarrowOddTargetDenseSupplyCm`, and `trace_of_slots_items_bounded` -/

section SupplyAndCommitBounded
open private bulkLink fenceLink queueLink queuePort off from NarrowOddOrdinarySupplyCm
open private orient encode lookupLink denseLink densePort from NarrowOddTargetDenseSupplyCm

theorem ordinarySupply_exec_bounded (w b M U O W S B : ℕ)
    (ordinary : List BulkMarkedReportBatchCm.Report) (source : List Request) (prior : List Cell)
    {hs : List (List Archive)} {work : ℕ}
    (trace : NarrowOddSourceQueueCm.Trace w b O W S B (BulkMarkedBatchJoinCm.entries ordinary) 0 source hs work)
    (total : NarrowSourceRepliesFencesCm.span source < 2 ^ w)
    (fences : ∀ j ∈ NarrowSourceRepliesFencesCm.boundedJobs w 0 source (by simpa using total),
      NarrowOddSourceFencesCm.fullRoom j ≤ U ∧ width (NarrowSourceRepliesFencesCm.input j) ≤ U ∧
      width (NarrowSourceRepliesFencesCm.context j) ≤ U ∧
      width (NarrowSourceRepliesFencesCm.endContext j) ≤ U ∧
      (NarrowOddSourceFencesCm.output j).length ≤ U)
    (fits : ∀ r ∈ ordinary, r.width = w ∧ BulkMarkedReportBatchCm.visits r ≤ M ∧
      width (BulkMarkedReportBatchCm.input r) ≤ M ∧ width (num w) ≤ M ∧
      (BulkMarkedReportBatchCm.output r).length ≤ M)
    (queryFit : ∀ l ∈ source.flatMap labels, BulkMarkedDictionaryCm.key l < 2 ^ w)
    (entryFit : ∀ e ∈ BulkMarkedBatchJoinCm.entries ordinary,
      BulkMarkedDictionaryCm.key e.tag < 2 ^ w ∧ (word e.witness.tree).length ≤ b)
    (nonzero : 1 ≤ O) :
    let needed := source.flatMap labels
    let done := NarrowOddOrdinarySupplyCm.stopped
      (NarrowOddOrdinarySupplyCm.nativeState (BulkMarkedBatchJoinCm.done w ordinary needed)
        (Walk.place [] (.pair (num (NarrowSourceRepliesFencesCm.span source)) (num w)) []) [])
    NarrowOddOrdinarySupplyCm.block.Exec
      (NarrowOddOrdinarySupplyCm.initial (NarrowBulkJoinInputCm.before w ordinary source []) prior)
      (NarrowOddOrdinarySupplyCm.initial done ((batch id (NarrowOddSourceQueueCm.certs source hs)).reverse ++ prior))
      (((BulkMarkedReportBatchCm.price M ordinary.length + 1 +
          BulkMarkedRadixCm.price w b (BulkMarkedBatchJoinCm.entries ordinary) needed) + 1 +
        Walk.price NarrowOddSourceFencesCm.emitter.code (NarrowOddSourceFencesCm.emitter.fee U) source.length) + 1 + work) := by
  intro needed done
  have count : needed.length ≤ 2 ^ w := by
    change (source.flatMap labels).length ≤ 2 ^ w
    rw [List.length_flatMap]; exact total.le
  obtain ⟨looked, read⟩ := BulkMarkedBatchJoinCm.reached w b M ordinary needed fits queryFit count entryFit
  let n₀ := BulkMarkedBatchJoinCm.done w ordinary needed
  let src := Walk.place (batch BandShellRequestsCm.input source) (.pair (num 0) (num w)) []
  let full := Walk.place (BitTape.output w (NarrowOddSourceFencesCm.fences w 0 source))
    (.pair (num (NarrowSourceRepliesFencesCm.span source)) (num w)) []
  let afterLookup := NarrowOddOrdinarySupplyCm.initial (NarrowOddOrdinarySupplyCm.nativeState n₀ src []) prior
  let staged := NarrowOddOrdinarySupplyCm.initial (NarrowOddOrdinarySupplyCm.nativeState n₀ full []) prior
  have a := bulkLink.subrun looked
    (m := NarrowOddOrdinarySupplyCm.initial (NarrowBulkJoinInputCm.before w ordinary source []) prior)
    (s := afterLookup) (fun _ => rfl) (fun _ => rfl) (by
      rintro ((i | (i | i)) | _) h
      · exact (off bulkLink _ h i rfl).elim
      · rfl
      · rfl
      · rfl)
  have emission := NarrowOddSourceFencesCm.reached w 0 U source (by simpa using total) fences
  simp only [Nat.zero_add] at emission
  have b' := fenceLink.subrun emission (m := afterLookup) (s := staged) (fun _ => rfl) (fun _ => rfl) (by
    rintro ((i | (i | i)) | _) h
    · rfl
    · exact (off fenceLink _ h i rfl).elim
    · rfl
    · rfl)
  have q := NarrowOddSourceQueueCm.reached trace prior (by simpa using total)
    (fun e h => (entryFit e h).2) nonzero
  have aNe : NarrowOddSourceLapCm.repliesAt ≠ NarrowOddSourceLapCm.fenceAt := by nofun
  have c := queueLink.subrun q (m := staged)
    (s := NarrowOddOrdinarySupplyCm.initial done ((batch id (NarrowOddSourceQueueCm.certs source hs)).reverse ++ prior))
    (by
      intro p
      by_cases fence : p = NarrowOddSourceLapCm.fenceAt
      · subst p
        simp [Link.get, queueLink, injection, queuePort, staged, NarrowOddOrdinarySupplyCm.initial,
          NarrowOddOrdinarySupplyCm.bank, NarrowOddOrdinarySupplyCm.nativeState, NarrowOddOrdinarySupplyCm.fenceAt,
          full, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, NarrowOddSourceLapCm.fenceAt,
          BulkMatchedOrdinaryCm.bank, BulkMatchedSelectCm.bank, BulkMatchedSelectCm.fenceAt,
          Merge.setup, Merge.bank, Walk.place, Walk.bank]
      · by_cases reply : p = NarrowOddSourceLapCm.repliesAt
        · subst p
          simp only [Link.get, queueLink, injection, queuePort, aNe, ite_true, staged,
            NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
            NarrowOddOrdinarySupplyCm.nativeState, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
            BulkMatchedOrdinaryCm.bank, BulkMatchedSelectCm.bank, Merge.setup]
          exact read.symm
        · simp only [Link.get, queueLink, injection, queuePort, fence, reply, ite_false, staged,
            NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank, Sum.elim_inr]
          rcases p with (i | i)
          · rcases i with i | i
            · cases i <;> first | rfl | exact (fence rfl).elim | exact (reply rfl).elim
            · cases i <;> rfl
          · rcases i with i | (i | u)
            · cases i <;> rfl
            · cases i <;> rfl
            · cases u; rfl)
    (by
      intro p
      by_cases f : p = NarrowOddSourceLapCm.fenceAt
      · subst p
        simp [Link.get, queueLink, injection, queuePort, NarrowOddOrdinarySupplyCm.initial,
          NarrowOddOrdinarySupplyCm.bank, done, NarrowOddOrdinarySupplyCm.stopped,
          NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, NarrowOddSourceLapCm.fenceAt,
          BulkMatchedSelectCm.bank, BulkMatchedSelectCm.fenceAt, Merge.setup, Merge.bank]
      · by_cases r : p = NarrowOddSourceLapCm.repliesAt
        · subst p
          simp [Link.get, queueLink, injection, queuePort, NarrowOddOrdinarySupplyCm.initial,
            NarrowOddOrdinarySupplyCm.bank, done, NarrowOddOrdinarySupplyCm.stopped,
            NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, NarrowOddSourceLapCm.repliesAt,
            NarrowOddSourceLapCm.fenceAt, BulkMatchedSelectCm.bank, BulkMatchedSelectCm.repliesAt,
            BulkMatchedSelectCm.fenceAt, Merge.setup, Merge.bank]
        · simp [Link.get, queueLink, injection, queuePort, f, r, NarrowOddOrdinarySupplyCm.initial,
            NarrowOddOrdinarySupplyCm.bank])
    (by
      rintro (p | p) no
      · by_cases f : p = NarrowOddOrdinarySupplyCm.fenceAt
        · subst p
          exact (off queueLink _ no NarrowOddSourceLapCm.fenceAt (by simp [queueLink, injection, queuePort])).elim
        · by_cases r : p = NarrowOddOrdinarySupplyCm.repliesAt
          · subst p
            exact (off queueLink _ no NarrowOddSourceLapCm.repliesAt
              (by simp [queueLink, injection, queuePort, aNe])).elim
          · simp only [staged, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank, Sum.elim_inl,
              done, NarrowOddOrdinarySupplyCm.stopped, f, r, or_self, ite_false]
            rcases p with i | (i | i)
            · rfl
            · cases i <;> first | rfl | exact (f rfl).elim
            · rfl
      · by_cases f : p = NarrowOddSourceLapCm.fenceAt
        · subst p; rfl
        · by_cases r : p = NarrowOddSourceLapCm.repliesAt
          · subst p; rfl
          · exact (off queueLink _ no p (by simp [queueLink, injection, queuePort, f, r])).elim)
  exact (a.seq b').seq c

private theorem denseOff {I : Type} (l : Link I NarrowOddTargetDenseSupplyCm.Tape)
    (p : NarrowOddTargetDenseSupplyCm.Tape) (h : l.fromSlot p = none)
    (i : I) (on : l.toSlot i = some p) : False := by
  rw [l.forward i p on] at h; cases h

theorem denseSupply_exec_bounded (w b M : ℕ) (jobs : List NarrowOddTargetRowsCm.Job)
    (framed : List T) (targets : List ℕ)
    (exactFrames : framed = jobs.map NarrowOddTargetRowsCm.input)
    (fit : ∀ j ∈ jobs, j.width = w ∧ NarrowOddTargetRowsCm.room j ≤ M ∧
      width (NarrowOddTargetRowsCm.input j) ≤ M ∧ width (NarrowOddTargetRowsCm.context j) ≤ M ∧
      (NarrowOddTargetRowsCm.output j).length ≤ M)
    (queryFit : ∀ p ∈ targets, p < 2 ^ w) (count : targets.length < 2 ^ w)
    (entryFit : ∀ r ∈ NarrowOddTargetRowsCm.rows (jobs.map NarrowOddTargetRowsCm.Job.certificate),
      r.1 < 2 ^ w ∧ r.2.length ≤ b)
    (denseFit : ∀ t ∈ NarrowOddTargetLookupCm.slots (jobs.map NarrowOddTargetRowsCm.Job.certificate) targets,
      width (t.getD .nil) ≤ b) :
    let cs := jobs.map NarrowOddTargetRowsCm.Job.certificate
    NarrowOddTargetDenseSupplyCm.block.Exec
      (NarrowOddTargetDenseSupplyCm.initial w targets framed)
      (NarrowOddTargetDenseSupplyCm.final w cs targets)
      ((((batch NarrowOddTargetRowsCm.input jobs).length + 1 + 1 +
          NarrowOddTargetRowsCm.price M jobs.length) + 1 +
        NarrowOddTargetLookupCm.price w b cs targets) + 1 +
      NarrowBandTargetDenseCm.price w b (NarrowOddTargetLookupCm.slots cs targets)) := by
  intro cs
  let data := batch NarrowOddTargetRowsCm.input jobs
  let prior := NarrowOddTargetLookupCm.start w [] targets
  let fences := NarrowBandTargetDenseMountCm.standby w targets
  let forward := NarrowOddTargetDenseSupplyCm.bank (Walk.place data (num w) []) prior fences []
  let tableInput := NarrowOddTargetDenseSupplyCm.bank (Walk.place (BitTape.input w (NarrowOddTargetRowsCm.rows cs)) (num w) []) prior fences []
  let looked := NarrowOddTargetLookupCm.done w cs targets
  let stored := NarrowOddTargetDenseSupplyCm.bank (Walk.place (looked (.inl .values)) (num w) [])
    (fun p => if p = (.inl .values : NarrowOddTargetDenseSupplyCm.LookupTape) then [] else looked p) fences []
  have dataExact : batch id framed = data := by
    simp only [exactFrames, data, batch, List.flatMap_map, id_eq]
  have a := orient.subrun (PrivateRowChronologyCm.flush_exec data [])
    (m := NarrowOddTargetDenseSupplyCm.initial w targets framed) (s := forward)
    (by intro i; cases i; exact congrArg List.reverse dataExact.symm; rfl)
    (by intro i; cases i; rfl; exact List.append_nil _)
    (by
      rintro (i | (i | (i | u))) h
      · cases i <;> first | rfl | exact (denseOff orient _ h true rfl).elim
      · rfl
      · rfl
      · cases u; exact (denseOff orient _ h false rfl).elim)
  have b' := encode.subrun (NarrowOddTargetRowsCm.reached jobs w M fit) (m := forward) (s := tableInput)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) h
      · exact (denseOff encode _ h i rfl).elim
      · rfl)
  have c := lookupLink.subrun (NarrowOddTargetLookupCm.reached w b cs targets queryFit count.le entryFit)
    (m := tableInput) (s := stored)
    (by rintro (i | i); cases i <;> rfl; cases i <;> rfl)
    (by rintro (i | i); cases i <;> rfl; cases i <;> rfl)
    (by
      rintro (i | ((i | i) | _)) h
      · cases i <;> first | rfl | exact (denseOff lookupLink _ h (.inl .values) rfl).elim
      · cases i with
        | values => rfl
        | edges => exact (denseOff lookupLink _ h (.inl .edges) rfl).elim
        | oldEdges => exact (denseOff lookupLink _ h (.inl .oldEdges) rfl).elim
        | oldValues => exact (denseOff lookupLink _ h (.inl .oldValues) rfl).elim
        | buffer => exact (denseOff lookupLink _ h (.inl .buffer) rfl).elim
        | result => exact (denseOff lookupLink _ h (.inl .result) rfl).elim
      · cases i <;> rfl
      · rfl)
  have count' : 0 + (NarrowOddTargetLookupCm.slots cs targets).length < 2 ^ w := by
    simpa only [NarrowOddTargetLookupCm.slots, List.length_map, Nat.zero_add] using count
  have dense := NarrowBandTargetDenseCm.reached w 0 b (NarrowOddTargetLookupCm.slots cs targets) count' denseFit
  have payload : looked (.inl .result) =
      BitTape.output w (NarrowBandTargetDenseCm.sparse 0 (NarrowOddTargetLookupCm.slots cs targets)) := by
    rw [NarrowOddTargetLookupCm.ticketStream]; rfl
  have beforeFencesAll : ∀ (ts : List ℕ) (i : ℕ), NarrowBandTargetDenseCm.fences i (ts.map (fun _ => none)) =
      NarrowBandTargetDenseCm.fences i (NarrowOddTargetLookupCm.slots cs ts) := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons q qs ih =>
      intro i; simp only [List.map_cons, NarrowOddTargetLookupCm.slots, NarrowBandTargetDenseCm.fences]
      exact congrArg (List.cons (i + 1, [])) (ih (i + 1))
  have d := denseLink.subrun dense (m := stored) (s := NarrowOddTargetDenseSupplyCm.final w cs targets)
    (by
      rintro ((i | i) | i)
      · cases i with
        | edges =>
          simpa [stored, Link.get, denseLink, injection, densePort, fences, NarrowOddTargetDenseSupplyCm.bank,
            NarrowBandTargetDenseMountCm.standby, NarrowBandTargetDenseMountCm.targetFences,
            NarrowBandTargetDenseCm.start, NarrowBandTargetDenseCm.bank, NarrowBandTargetDenseCm.hitsAt,
            BulkMatchedSelectCm.bank, BulkMatchedSelectCm.repliesAt,
            Merge.setup, Merge.bank] using congrArg (BitTape.output w) (beforeFencesAll targets 0).symm
        | values => exact payload.symm
        | _ => rfl
      · cases i <;> rfl
      · cases i <;> rfl)
    (by rintro ((i | i) | i); cases i <;> rfl; cases i <;> rfl; cases i <;> rfl)
    (by
      rintro (i | ((p | p) | (i | u))) h
      · rfl
      · cases p <;> first | rfl | exact (denseOff denseLink _ h NarrowBandTargetDenseCm.hitsAt rfl).elim
      · cases p <;> rfl
      · by_cases hit : i = NarrowBandTargetDenseCm.hitsAt
        · subst i; rfl
        · exact (denseOff denseLink _ h i (by simp [denseLink, injection, densePort, hit])).elim
      · cases u; rfl)
  exact ((a.seq b').seq c).seq d

open private slotMulti from Wave3GConcreteGoldenNarrowPlanBridgeCm in
def wrapSlotMulti (srcReqs : List Request) (hs : List (List Archive)) :
    Option Certificate → List Multi :=
  slotMulti srcReqs hs

open private slotItems from Wave3GConcreteGoldenNarrowPlanBridgeCm in
def wrapSlotItems {N n m : ℕ} (P : FieldSlot m → Proposal N n)
    (book : LateUniformProbeFamily.Tuple P)
    (srcReqs : List Request) (hs : List (List Archive)) (opt : Option Certificate) :
    List NarrowOddCertificateSurveyCm.Item :=
  slotItems P book srcReqs hs opt

open private slotMulti slotItems exact_archive_paired from Wave3GConcreteGoldenNarrowPlanBridgeCm in
theorem trace_of_slots_items_bounded {N nGrp m : ℕ}
    (P : FieldSlot m → Proposal N nGrp) (book : LateUniformProbeFamily.Tuple P)
    (srcReqs : List Request) (hs : List (List Archive))
    (certWCap bookW itemsPerSlotCap oneFeeCap frameWCap : ℕ)
    (hBookW : width (Wave3GCompactProbeMount.encoded P (some book)) ≤ bookW) :
    let slotCap := commitSlotFeeCap certWCap bookW (itemsPerSlotCap * (frameWCap + 1))
      (slotSurveyVisitsCap itemsPerSlotCap oneFeeCap frameWCap) + 22
    ∀ (slots : List (Option Certificate)) (old : List Public) (keys : List Cell),
      (∀ c, some c ∈ slots → some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs) →
      (∀ o ∈ slots, ∀ mu ∈ wrapSlotMulti srcReqs hs o, ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2) →
      (∀ c, some c ∈ slots → width (PrivateCompletionDictionaryCm.record c) ≤ certWCap) →
      (∀ o ∈ slots, (wrapSlotItems P book srcReqs hs o).length ≤ itemsPerSlotCap ∧
        (∀ it ∈ wrapSlotItems P book srcReqs hs o, NarrowOddCertificateSurveyCm.oneFee it ≤ oneFeeCap) ∧
        (∀ it ∈ wrapSlotItems P book srcReqs hs o, width (CorrectedArchiveFrameCm.frame it.job) ≤ frameWCap)) →
      ∃ work, work ≤ slots.length * slotCap ∧
        NarrowOddTargetCommitQueueCm.Trace
          (shiftedBook (Wave3GCompactProbeMount.encoded P (some book)))
          (NarrowOddHistoryEvidenceCm.readable slots)
          (CorrectedArchiveLedgerAppendCm.stream old).reverse
          (CorrectedArchiveLedgerAppendCm.stream (old ++ NarrowOddCertificateSurveyCm.rows
            (slots.flatMap (wrapSlotItems P book srcReqs hs)))).reverse
          keys
          ((certificates (slots.flatMap (wrapSlotMulti srcReqs hs))).reverse ++ keys)
          work
  | [], old, keys, _, _, _, _ =>
      ⟨0, Nat.zero_le _, by
        simp only [NarrowOddHistoryEvidenceCm.readable, List.map_nil, List.flatMap_nil,
          NarrowOddCertificateSurveyCm.rows, List.append_nil, certificates,
          PrivateCompletionDictionaryCm.frames, batch, List.reverse_nil, List.nil_append]
        exact .done _ _⟩
  | none :: rest, old, keys, hInCs, hFields, hCertW, hItemsBnd => by
      obtain ⟨wRest, hWRest, hRest⟩ := trace_of_slots_items_bounded P book srcReqs hs
        certWCap bookW itemsPerSlotCap oneFeeCap frameWCap hBookW rest old keys
        (fun c hc => hInCs c (List.mem_cons_of_mem _ hc))
        (fun o ho => hFields o (List.mem_cons_of_mem _ ho))
        (fun c hc => hCertW c (List.mem_cons_of_mem _ hc))
        (fun o ho => hItemsBnd o (List.mem_cons_of_mem _ ho))
      have hMiss := miss_slot_fee_le_cap certWCap bookW (itemsPerSlotCap * (frameWCap + 1))
        (slotSurveyVisitsCap itemsPerSlotCap oneFeeCap frameWCap)
      refine ⟨NarrowOddTargetCommitQueueCm.fee T.nil 5 + 2 + wRest, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · simpa only [NarrowOddHistoryEvidenceCm.readable, List.map_cons, NarrowOddTargetRowsCm.raw,
          Option.map_none, Option.getD_none, List.flatMap_cons, wrapSlotItems, wrapSlotMulti,
          slotItems, slotMulti, List.flatMap_nil,
          List.nil_append] using NarrowOddTargetCommitQueueCm.Trace.next (.miss _ _) hRest
  | some c :: rest, old, keys, hInCs, hFields, hCertW, hItemsBnd => by
      have hcIn := hInCs c List.mem_cons_self
      let ex := exact_archive_paired srcReqs hs c hcIn
      let idx := ex.choose
      let h1 := ex.choose_spec.choose
      let h2 := ex.choose_spec.choose_spec.choose
      let sReq := srcReqs[idx]'h1
      let hits := hs[idx]'h2
      let mu : Multi := ⟨sReq.archive, NarrowOddLiveCommitCm.chosen sReq hits⟩
      have hMuMem : mu ∈ wrapSlotMulti srcReqs hs (some c) := by
        simp only [wrapSlotMulti, slotMulti, dite_eq_left hcIn, List.mem_singleton]; rfl
      have hMuCert : c = NarrowOddCertificateCommitCm.certificate mu.source mu.bulk :=
        ex.choose_spec.choose_spec.choose_spec.2
      have hF : ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2 :=
        hFields (some c) List.mem_cons_self mu hMuMem
      let r := shiftedBook_ready_of_field_bounds P book mu.source mu.bulk hF
      have hHit : NarrowOddTargetCommitQueueCm.Commits
          (shiftedBook (Wave3GCompactProbeMount.encoded P (some book)))
          (NarrowOddTargetRowsCm.raw (some c))
          (CorrectedArchiveLedgerAppendCm.stream old).reverse
          (CorrectedArchiveLedgerAppendCm.stream (old ++ NarrowOddCertificateSurveyCm.rows r.selected)).reverse
          keys ((segment (PrivateCompletionDictionaryCm.record c)).reverse ++ keys)
          (NarrowOddLedgerCommitCm.price c (shiftedBook (Wave3GCompactProbeMount.encoded P (some book))) r.selected) := by
        have one := NarrowOddTargetCommitQueueCm.Commits.hit r.source r.bulk r.selected old keys
          r.exactArchives r.resident
        change NarrowOddTargetCommitQueueCm.Commits _ (PrivateCompletionDictionaryCm.record c) _ _ _ _ _
        rw [hMuCert]; exact one
      obtain ⟨wRest, hWRest, hRest⟩ := trace_of_slots_items_bounded P book srcReqs hs
        certWCap bookW itemsPerSlotCap oneFeeCap frameWCap hBookW rest
        (old ++ NarrowOddCertificateSurveyCm.rows r.selected)
        ((segment (PrivateCompletionDictionaryCm.record c)).reverse ++ keys)
        (fun c' hc' => hInCs c' (List.mem_cons_of_mem _ hc'))
        (fun o ho => hFields o (List.mem_cons_of_mem _ ho))
        (fun c' hc' => hCertW c' (List.mem_cons_of_mem _ hc'))
        (fun o ho => hItemsBnd o (List.mem_cons_of_mem _ ho))
      have hSlotItemsEq : wrapSlotItems P book srcReqs hs (some c) = r.selected := by
        simp only [wrapSlotItems, slotItems, slotMulti, dite_eq_left hcIn, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact dite_eq_left hF
      have hSlotMultiEq : wrapSlotMulti srcReqs hs (some c) = [mu] := by
        simp only [wrapSlotMulti, slotMulti, dite_eq_left hcIn]; rfl
      have hRowsAssoc : old ++ NarrowOddCertificateSurveyCm.rows r.selected ++
            NarrowOddCertificateSurveyCm.rows (rest.flatMap (wrapSlotItems P book srcReqs hs)) =
          old ++ NarrowOddCertificateSurveyCm.rows ((some c :: rest).flatMap (wrapSlotItems P book srcReqs hs)) := by
        simp only [List.flatMap_cons, hSlotItemsEq, NarrowOddCertificateSurveyCm.rows, List.map_append,
          List.append_assoc]
      have hKeysAssoc : (certificates (rest.flatMap (wrapSlotMulti srcReqs hs))).reverse ++
            ((segment (PrivateCompletionDictionaryCm.record c)).reverse ++ keys) =
          (certificates ((some c :: rest).flatMap (wrapSlotMulti srcReqs hs))).reverse ++ keys := by
        simp only [List.flatMap_cons, hSlotMultiEq, List.singleton_append, certificates,
          PrivateCompletionDictionaryCm.frames, List.map_cons, batch, List.flatMap_cons,
          List.reverse_append, List.append_assoc]
        have hMC : mu.certificate = c := hMuCert.symm
        rw [hMC]
      rw [hRowsAssoc, hKeysAssoc] at hRest
      have hIt := hItemsBnd (some c) List.mem_cons_self
      rw [hSlotItemsEq] at hIt
      have hDispLe := survey_display_len_le r.selected hIt.1 hIt.2.2
      have hVisLe := survey_visits_le_cap r.selected hIt.1 hIt.2.1 hIt.2.2
      have hHitLe := hit_slot_fee_le_cap c (Wave3GCompactProbeMount.encoded P (some book)) r.selected
        (hCertW c List.mem_cons_self) hBookW hDispLe hVisLe
      refine ⟨_, ?_, .next hHit hRest⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, NarrowOddTargetRowsCm.raw,
        Option.map_some, Option.getD_some]
      omega

end SupplyAndCommitBounded

end Wave3GConcreteGoldenSingleBandWorkStepCm

#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.widthMountCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.widthMount_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.ordinalPlanCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.ordinalPlanMount_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.groupOpeningBaseCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.actual_wire_and_requests_le
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.fieldShellPass_of_read_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.shellWindowNext_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.lapKind_exec_of_read_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.sourceWindows_block_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.bandShells_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.producerPrefix_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.ordinarySupply_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.denseSupply_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkStepCm.trace_of_slots_items_bounded
