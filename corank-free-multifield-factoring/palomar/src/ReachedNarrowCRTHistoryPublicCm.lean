/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryWidthMountCm
public import NarrowHistoryBandWireMountCm
public import Batteries.Tactic.OpenPrivate
public import NarrowHistoryShellMountCm
import all NarrowHistoryBandWireMountCm
import all NarrowBandShellsCm

public section

/-! Isolate the shell producer's inputs on the actual History carrier.
The public band initialization and shell can replay on distinct retained
Main stores with the same accepted setup, target windows and band suffix. -/
noncomputable section
namespace ReachedNarrowCRTHistoryPublicCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open NarrowHistoryDensePortsCm (History historySetup historyWindows)
open NarrowHistoryShellMountCm (Core Band Tape port access copyWindows planned)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off)
open NarrowHistoryShellMountCm (select)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 155000

abbrev Scratch := NarrowHistoryDensePortsCm.Scratch

@[expose] def windowIn : Tape := .inl (.inl historyWindows)
@[expose] def windowOut : Tape := port (.inl NarrowShellWindowQueueCm.windowsAt)
@[expose] def bandHistoryAt : History := NarrowBandWindowRequestMountCm.fromQueue (.inr (.inr .band))

@[expose] def visible : Tape → Prop
  | .inl (.inl i) => access i ∨ i=bandHistoryAt
  | .inl (.inr _) => True
  | .inr _ => True

@[expose] def Agree (a b : Store Tape Cell) : Prop := ∀ p, visible p → a p=b p

theorem entered (a b : Store Core Cell)
    (setup : ∀ p, a (.inl (historySetup p))=b (.inl (historySetup p)))
    (windows : a (.inl historyWindows)=b (.inl historyWindows))
    (suffix : a (.inl bandHistoryAt)=b (.inl bandHistoryAt))
    (scratch : ∀ p : Scratch, a (.inr p)=b (.inr p)) :
    Agree (Block.fill Band a) (Block.fill Band b) := by
  rintro ((i|i)|i) publicPort
  · change access i ∨ i=bandHistoryAt at publicPort
    rcases publicPort with ((rfl|⟨p,rfl⟩)|rfl)
    · exact windows
    · exact setup p
    · exact suffix
  · exact scratch i
  · rfl

theorem header_visible : visible NarrowHistoryCapsMountCm.headerAt :=
  Or.inl (Or.inr ⟨CompactSourcePlanCm.headerPort,rfl⟩)

theorem band_visible : visible NarrowHistoryBandWireMountCm.bandAt := Or.inr rfl

theorem window_visible : visible windowIn := Or.inl (Or.inl rfl)

theorem port_visible (i : Band) : visible (port i) := by
  cases hit : port i with
  | inl p =>
    cases p with
    | inl j => exact Or.inl (NarrowHistoryShellMountCm.public_read j hit)
    | inr j => trivial
  | inr p => trivial

@[expose] def project (m : Store Tape Cell) : Store Band Cell := fun i=>m (port i)

theorem projection {a b : Store Tape Cell} (same : Agree a b) : project a=project b :=
  funext (fun p=>same (port p) (port_visible p))

@[expose] def copied (m : Store Tape Cell) : Store Tape Cell :=
  fun p=>if p=windowOut then m windowIn else m p

theorem copied_run (m : Store Tape Cell) (blank : m windowOut=[]) :
    copyWindows.Exec m (copied m) (3*(m windowIn).length+4) := by
  letI : DecidableEq Tape := Classical.decEq _
  exact Block.copy_exec windowIn windowOut (m := m) (s := copied m) (by nofun) rfl blank (ite_eq_left rfl)
    (fun _ miss => (ite_eq_right miss).symm)

theorem copied_agree {a b : Store Tape Cell} (same : Agree a b) : Agree (copied a) (copied b) := by
  intro i seen
  unfold copied
  rw [same windowIn window_visible,same i seen]

@[expose] def initialized (m : Store Tape Cell) (N : ℕ) (w : Window) : Store Tape Cell :=
  NarrowHistoryBandWireMountCm.placed (NarrowHistoryCapsMountCm.placed (copied m) N true true) w true

theorem capped_agree {a b : Store Tape Cell} (same : Agree a b) (N : ℕ) :
    Agree (NarrowHistoryCapsMountCm.placed (copied a) N true true)
      (NarrowHistoryCapsMountCm.placed (copied b) N true true) := by
  intro i seen
  unfold NarrowHistoryCapsMountCm.placed
  rw [copied_agree same i seen]

theorem initialized_agree {a b : Store Tape Cell} (same : Agree a b) (N : ℕ) (w : Window) :
    Agree (initialized a N w) (initialized b N w) := by
  intro i seen
  unfold initialized NarrowHistoryBandWireMountCm.placed
  rw [capped_agree same N i seen]

theorem initialized_hidden (m : Store Tape Cell) (N : ℕ) (w : Window) (i : Tape)
    (unseen : ¬visible i) : initialized m N w i=m i := by
  have noWin : i≠windowOut := fun h=>unseen (h.symm ▸ port_visible (.inl NarrowShellWindowQueueCm.windowsAt))
  have noSource : i≠NarrowHistoryCapsMountCm.sourceAt := fun h=>
    unseen (h.symm ▸ port_visible (.inl NarrowShellWindowQueueCm.capAt))
  have noCap : i≠NarrowHistoryCapsMountCm.bulkAt := fun h=>
    unseen (h.symm ▸ port_visible NarrowBandShellsCm.bulkCapAt)
  have noLimits : i≠NarrowHistoryBandWireMountCm.limitsAt := fun h=>
    unseen (h.symm ▸ port_visible (.inl (.inl (.inr (.inr (.inr .ctx))))))
  have noBulk : i≠NarrowHistoryBandWireMountCm.bulkAt := fun h=>
    unseen (h.symm ▸ port_visible NarrowBandShellsCm.bulkWindowAt)
  simp [initialized,NarrowHistoryBandWireMountCm.placed,NarrowHistoryCapsMountCm.placed,copied,
    noWin,noSource,noCap,noLimits,noBulk]

structure Ready (m : Store Tape Cell) (N n Q r : ℕ) (seed : T) (w : Window) : Prop where
  blank : m windowOut=[]
  header : copied m NarrowHistoryCapsMountCm.headerAt=
    tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed)
  source : copied m NarrowHistoryCapsMountCm.sourceAt=[]
  bulk : copied m NarrowHistoryCapsMountCm.bulkAt=[]
  band : NarrowHistoryCapsMountCm.placed (copied m) N true true NarrowHistoryBandWireMountCm.bandAt=
    BandTargetWindowFramesCm.suffix w
  limits : NarrowHistoryCapsMountCm.placed (copied m) N true true NarrowHistoryBandWireMountCm.limitsAt=[]
  window : NarrowHistoryCapsMountCm.placed (copied m) N true true NarrowHistoryBandWireMountCm.bulkAt=[]

theorem Ready.replay {a b : Store Tape Cell} {N n Q r : ℕ} {seed : T} {w : Window}
    (ready : Ready a N n Q r seed w) (same : Agree a b) : Ready b N n Q r seed w := by
  have blank := same windowOut (port_visible (.inl NarrowShellWindowQueueCm.windowsAt))
  have cap := capped_agree same N
  have copy := copied_agree same
  exact ⟨blank.symm.trans ready.blank,
    (copy _ header_visible).symm.trans ready.header,
    (copy _ (port_visible (.inl NarrowShellWindowQueueCm.capAt))).symm.trans ready.source,
    (copy _ (port_visible NarrowBandShellsCm.bulkCapAt)).symm.trans ready.bulk,
    (cap _ band_visible).symm.trans ready.band,
    (cap _ (port_visible (.inl (.inl (.inr (.inr (.inr .ctx))))))).symm.trans ready.limits,
    (cap _ (port_visible NarrowBandShellsCm.bulkWindowAt)).symm.trans ready.window⟩

@[expose] def boot := copyWindows.seq (NarrowHistoryCapsMountCm.block.seq NarrowHistoryBandWireMountCm.block)

theorem booted {m : Store Tape Cell} {N n Q r : ℕ} {seed : T} {w : Window}
    (pos : 0<N) (ready : Ready m N n Q r seed w) :
    ∃ paid, boot.Exec m (initialized m N w) paid := by
  obtain ⟨_,caps⟩ := NarrowHistoryCapsMountCm.reached _ N n Q r seed pos ready.header ready.source ready.bulk
  obtain ⟨_,band⟩ := NarrowHistoryBandWireMountCm.reached _ w ready.band ready.limits ready.window
  exact ⟨_,(copied_run m ready.blank).seq (caps.seq band)⟩

@[expose] def finished (m : Store Tape Cell) (out : Store Band Cell) := overlay select m out

private theorem hidden {p : Tape} (unseen : ¬visible p) : select.fromSlot p=none := by
  cases found : select.fromSlot p with
  | none => rfl
  | some i =>
    have on := select.backward p i found
    change some (port i)=some p at on
    exact (unseen (Option.some.inj on ▸ port_visible i)).elim

/-- Reuse the same reached local shell run while retaining each carrier's
own hidden registers. Returns exact source and ordinary bulk shell tapes. -/
theorem shells {a b : Store Tape Cell} (same : Agree a b) {out : Store Band Cell}
    {coins : List Bool} {work : ℕ} (run : NarrowBandShellsCm.block.Exec (project a) out coins work) :
    planned.Exec a (finished a out) coins work ∧
    planned.Exec b (finished b out) coins work ∧
    (∀ p, finished a out (port p)=finished b out (port p)) ∧
    (∀ i, ¬visible i → finished a out i=a i ∧ finished b out i=b i) := by
  have step (m : Store Tape Cell) (input : project m=project a) :
      planned.Exec m (finished m out) coins work := by
    apply NarrowHistoryShellMountCm.reached run
    · exact fun i => (congrFun input i).symm
    · exact fun i => (overlay_at select m out (i:=i) rfl).symm
    · intro i off
      exact (overlay_off select m out off).symm
  refine ⟨step a rfl, step b (projection same).symm, ?_, ?_⟩
  · intro i
    exact (overlay_at select a out (i:=i) rfl).trans (overlay_at select b out (i:=i) rfl).symm
  · intro i unseen
    exact ⟨overlay_off select a out (hidden unseen),overlay_off select b out (hidden unseen)⟩

@[expose] def widened (m : Store Tape Cell) (N : ℕ) (w : Window) : Store Tape Cell :=
  NarrowHistoryWidthMountCm.placed (initialized m N w) N

theorem widened_agree {a b : Store Tape Cell} (same : Agree a b) (N : ℕ) (w : Window) :
    Agree (widened a N w) (widened b N w) := by
  intro i seen
  unfold widened NarrowHistoryWidthMountCm.placed
  rw [initialized_agree same N w i seen]

theorem widened_hidden (m : Store Tape Cell) (N : ℕ) (w : Window) (i : Tape)
    (unseen : ¬visible i) : widened m N w i=m i := by
  have numericVisible : visible NarrowHistoryWidthMountCm.numericAt := True.intro
  have off : i≠NarrowHistoryWidthMountCm.numericAt := fun h=>unseen (h.symm ▸ numericVisible)
  simp only [widened,NarrowHistoryWidthMountCm.placed,ite_eq_right off]
  exact initialized_hidden m N w i unseen

/-- Use the original width mount and its exact numerical write. Both
reached shell executions have the same source and ordinary bulk inputs. -/
theorem width_shells {a b : Store Tape Cell} {N : ℕ} {w : Window} {wa wb : ℕ}
    (runA : NarrowHistoryWidthMountCm.block.Exec (initialized a N w) (widened a N w) wa)
    (runB : NarrowHistoryWidthMountCm.block.Exec (initialized b N w) (widened b N w) wb)
    (publicInput : Agree a b) {out : Store Band Cell} {coins : List Bool} {work : ℕ}
    (shell : NarrowBandShellsCm.block.Exec (project (widened a N w)) out coins work) :
    (NarrowHistoryWidthMountCm.block.draw.seq planned).Exec (initialized a N w)
      (finished (widened a N w) out) coins (wa+1+work) ∧
    (NarrowHistoryWidthMountCm.block.draw.seq planned).Exec (initialized b N w)
      (finished (widened b N w) out) coins (wb+1+work) ∧
    (∀ p, finished (widened a N w) out (port p)=finished (widened b N w) out (port p)) ∧
    ∀ i, ¬visible i → finished (widened a N w) out i=a i ∧ finished (widened b N w) out i=b i := by
  obtain ⟨aa,bb,publicOut,hiddenOut⟩ := shells (widened_agree publicInput N w) shell
  refine ⟨by simpa only [List.nil_append] using runA.draw.seq aa,
    by simpa only [List.nil_append] using runB.draw.seq bb,publicOut,?_⟩
  intro i unseen
  exact ⟨(hiddenOut i unseen).1.trans (widened_hidden a N w i unseen),
    (hiddenOut i unseen).2.trans (widened_hidden b N w i unseen)⟩

/-- The two shell outputs are already on the two native input ports of
the common ticket program. -/
theorem shell_inputs (a b : Store Tape Cell) (out : Store Band Cell) :
    finished a out (.inl NarrowHistoryBulkInputCm.sourceAt)=
      finished b out (.inl NarrowHistoryBulkInputCm.sourceAt) ∧
    finished a out (.inl NarrowHistoryBulkInputCm.ordinaryAt)=
      finished b out (.inl NarrowHistoryBulkInputCm.ordinaryAt) := by
  constructor
  · exact (overlay_at select a out (i:=NarrowBandShellsCm.sourceAt) rfl).trans
      (overlay_at select b out (i:=NarrowBandShellsCm.sourceAt) rfl).symm
  · exact (overlay_at select a out (i:=NarrowBandShellsCm.bulkAt) rfl).trans
      (overlay_at select b out (i:=NarrowBandShellsCm.bulkAt) rfl).symm

/-- The reached ticket preparer consumes identical typed shell streams
and installs the same native bulk before-store on both History carriers. -/
theorem ticket_input (a b : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (targetWidth w M : ℕ) (ps : List ℕ) (old ks : List Cell) (bad : Bool)
    (ordinary : List BulkMarkedReportBatchCm.Report) (rs : List NarrowSourceTicketBatchCm.Report)
    (prior : List Cell)
    (fits : ∀ r∈rs,r.w=w ∧ NarrowSourceTicketBatchCm.visits r≤M ∧
      TreeIO.width (BandShellRequestsCm.input r.shell)≤M ∧ TreeIO.width (num w)≤M ∧
      (NarrowSourceTicketBatchCm.output r).length≤M) :
    let base := NarrowBulkJoinInputCm.base (batch (fun r=>BandShellRequestsCm.input r.shell) rs)
      (batch BulkMarkedReportBatchCm.input ordinary) prior [] [] (tape (num w))
    let full := NarrowBulkJoinInputCm.before w ordinary (rs.map NarrowSourceTicketBatchCm.Report.shell) prior
    let arm := fun history bulk=>NarrowHistoryDenseSearchCm.armed history s bulk targetWidth ps old ks bad
    NarrowHistoryBulkInputCm.block.Exec (arm a base) (arm a full) (NarrowBulkJoinInputCm.price w M rs) ∧
    NarrowHistoryBulkInputCm.block.Exec (arm b base) (arm b full) (NarrowBulkJoinInputCm.price w M rs) ∧
    ∀ p, arm a full (NarrowHistoryBulkInputCm.bulkAt p)=arm b full (NarrowHistoryBulkInputCm.bulkAt p) := by
  intro base full arm
  exact ⟨NarrowHistoryBulkInputCm.reached a s targetWidth w M ps old ks bad ordinary rs prior fits,
    NarrowHistoryBulkInputCm.reached b s targetWidth w M ps old ks bad ordinary rs prior fits,
    fun p=>rfl⟩

end ReachedNarrowCRTHistoryPublicCm

#print axioms ReachedNarrowCRTHistoryPublicCm.projection
#print axioms ReachedNarrowCRTHistoryPublicCm.initialized_hidden
#print axioms ReachedNarrowCRTHistoryPublicCm.Ready.replay
#print axioms ReachedNarrowCRTHistoryPublicCm.booted
#print axioms ReachedNarrowCRTHistoryPublicCm.shells
#print axioms ReachedNarrowCRTHistoryPublicCm.width_shells
#print axioms ReachedNarrowCRTHistoryPublicCm.shell_inputs
#print axioms ReachedNarrowCRTHistoryPublicCm.ticket_input
