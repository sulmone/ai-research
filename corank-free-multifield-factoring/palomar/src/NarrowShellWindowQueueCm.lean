/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowFieldShellPassCm
public import CorrectedBandTargetQueueCm
import all NarrowFieldPacketRequestsCm
import all NarrowCensusFieldsCm
import all NarrowCensusReuseCm
import all CorrectedBandTargetQueueCm
import all NarrowFieldShellPassCm

public section

/-! Consume original band windows in order. Each completed shell pass
adds only its own new records to the shared source tape. -/
noncomputable section
namespace NarrowShellWindowQueueCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open CompactSourceTemplateCm (Window)
open TreeIO (tape width)

set_option maxRecDepth 38000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 150000

abbrev Worker := NarrowFieldShellPassCm.Tape
inductive Extra where
  | windows | output | cap
  deriving DecidableEq
@[expose] instance : Fintype Extra := ⟨{.windows,.output,.cap},by intro i;cases i <;> simp⟩
abbrev Tape := Worker ⊕ Extra
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (w : Store Worker Cell) (pending result cap : List Cell) : Store Tape Cell
  | .inl p=>w p
  | .inr .windows=>pending
  | .inr .output=>result
  | .inr .cap=>cap

@[expose] def windowsAt : Tape := .inr .windows
@[expose] def outputAt : Tape := .inr .output
@[expose] def capAt : Tape := .inr .cap
private def fieldWindow : Worker := .inl (.inl (.inl (.inr .resident)))
private def workContext : Worker := .inr (.inl (.inr (.inl .ctx)))
@[expose] def shellContext : Worker := .inr (.inr (.inr .ctx))
@[expose] def setupAt (p : FreshSetupEntryCm.Tape) : Worker := .inl (.inl (.inl (.inl (.inl p))))

private def worker := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def header : Link RelaxedTerminalQueueCm.Header.Tape Tape where
  toSlot
    | .pending=>some windowsAt
    | .address=>some (.inl fieldWindow)
    | .reverse=>none
  fromSlot
    | .inr .windows=>some .pending
    | .inl (.inl (.inl (.inl (.inr .resident))))=>some .address
    | _=>none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by
    rintro (((((_|p)|_)|_)|_)|q) i h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases h
    · cases h
    · cases q <;> cases h; rfl

private def gatherPort : Once.Port → Tape
  | .x=>.inl NarrowFieldShellPassCm.output
  | .out=>outputAt
private def gather := injection gatherPort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
def load := header.call RelaxedTerminalQueueCm.Header.rule .take .done RelaxedTerminalQueueCm.Header.stopped
def copyCap := Block.copy capAt (.inl workContext) (by nofun)

private def keep : Tape → Bool
  | .inr _=>true
  | .inl (.inl (.inl (.inl (.inl (.inl _)))))=>true
  | .inl (.inr (.inr (.inr .ctx)))=>true
  | _=>false

@[expose] def blankWorker (s : Store FreshSetupEntryCm.Tape Cell) (b : T) : Store Worker Cell
  | .inl (.inl (.inl (.inl (.inl p))))=>s p
  | .inr (.inr (.inr .ctx))=>tape b
  | _=>[]

@[expose] def readyWorker (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (b : T) (cap : ℕ) : Store Worker Cell :=
  NarrowFieldShellPassCm.bank (NarrowOrdinalPlanMountCm.start s w)
    (NarrowPacketShellPassCm.bank
      (NarrowPacketGroupedPassCm.bank (NarrowFieldPacketRequestsCm.unopened []) (NarrowGroupedPassCm.start [] cap []))
      (NarrowArchiveShellMountCm.bank (fun _=>[]) (Walk.place [] b [])))

@[expose] def place (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (cap : ℕ) (ws : List Window) (out : List Cell) :=
  bank (blankWorker s b) (CorrectedBandTargetQueueCm.queue ws) out (tape (NarrowGroupFramesCm.context none cap))

def lapKind (k : NarrowFieldPacketRequestsCm.Kind) :=
  ((load.seq copyCap).draw.seq (worker.drawSub (NarrowFieldShellPassCm.block k))).seq
  ((gather.subcall Wire.Cat.block).seq (Sweep.program keep)).draw

def lap := lapKind .source
def block := lap.again windowsAt

def setWindow (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (w : Window) : Store Worker Cell :=
  fun i=>if i=fieldWindow then tape w.tree else blankWorker s b i

theorem header_read (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (cap : ℕ)
    (w : Window) (ws : List Window) (out : List Cell) :
    load.Exec (place s b cap (w::ws) out)
      (bank (setWindow s b w) (CorrectedBandTargetQueueCm.queue ws) out
        (tape (NarrowGroupFramesCm.context none cap))) (2*width w.tree+2) := by
  let rest := CorrectedBandTargetQueueCm.queue ws
  have clean : Cell.last∉tape w.tree := by simp [tape,bits]
  have a := RelaxedTerminalQueueCm.Header.take (tape w.tree) rest [] clean
  have b' := RelaxedTerminalQueueCm.Header.back rest [] (tape w.tree).reverse
  rw [List.append_nil] at a b'
  rw [List.reverse_reverse,List.length_reverse,TreeIO.tape_len] at b'
  rw [TreeIO.tape_len] at a
  apply header.invoke RelaxedTerminalQueueCm.Header.stopped ((a.trans b').mono (by omega))
  · intro i
    cases i with
    | pending =>
      change tape w.tree ++ Cell.last :: rest = CorrectedBandTargetQueueCm.queue (w::ws)
      simp [rest,CorrectedBandTargetQueueCm.queue,batch,Packing.segment,List.append_assoc]
    | address => rfl
    | reverse => rfl
  · intro i
    cases i with
    | pending => rfl
    | address =>
      change tape w.tree=(if fieldWindow=fieldWindow then tape w.tree else blankWorker s b fieldWindow)
      rw [ite_eq_left rfl]
    | reverse => rfl
  · rintro (p|i) off
    · by_cases h : p=fieldWindow
      · subst p
        cases (off.symm.trans (header.forward .address (.inl fieldWindow) rfl))
      · change blankWorker s b p=(if p=fieldWindow then tape w.tree else blankWorker s b p)
        rw [ite_eq_right h]
    · cases i <;> first | rfl | cases (off.symm.trans (header.forward .pending windowsAt rfl))

theorem cap_loaded (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (cap : ℕ)
    (w : Window) (ws : List Window) (out : List Cell) :
    copyCap.Exec (bank (setWindow s b w) (CorrectedBandTargetQueueCm.queue ws) out
      (tape (NarrowGroupFramesCm.context none cap)))
      (bank (readyWorker s w b cap) (CorrectedBandTargetQueueCm.queue ws) out
        (tape (NarrowGroupFramesCm.context none cap)))
      (3*(tape (NarrowGroupFramesCm.context none cap)).length+4) := by
  have blank : setWindow s b w workContext=[] := by
    change (if workContext=fieldWindow then tape w.tree else [])=[]
    rw [ite_eq_right (by nofun)]
  apply Block.copy_exec capAt (.inl workContext) (by nofun) rfl blank rfl
  rintro (p|_) off
  · have diff : p≠workContext := fun h=>off (congrArg Sum.inl h)
    change setWindow s b w p=readyWorker s w b cap p
    by_cases window : p=fieldWindow
    · subst p
      change (if fieldWindow=fieldWindow then tape w.tree else [])=tape w.tree
      rw [ite_eq_left rfl]
    · unfold setWindow
      rw [ite_eq_right window]
      rcases p with (((((p|q)|e)|u)|(f|i))|((p|(q|r))|(a|b')))
      · rfl
      · cases q <;> rfl
      · cases e <;> first | rfl | exact (window rfl).elim
      · cases u <;> rfl
      · cases f <;> rfl
      · cases i <;> rfl
      · rcases p with (p|(q|(r|t)))
        · cases p <;> rfl
        · cases q; rfl
        · cases r <;> rfl
        · cases t <;> rfl
      · cases q <;> first | rfl | exact (diff rfl).elim
      · rcases r with (x|((c|(f|(p|t)))|u))
        · cases x <;> rfl
        · rcases c with (mainPort|(scratchPort|archivePort)) <;> rfl
        · cases f <;> rfl
        · cases p <;> rfl
        · cases t <;> rfl
        · rfl
      · cases a <;> rfl
      · cases b' <;> rfl
  · rename_i p
    cases p <;> rfl

@[expose] def cleared (s : Store Worker Cell) : Store Worker Cell :=
  fun p=>if p=NarrowFieldShellPassCm.output then [] else s p

def cleanup (done : Store Worker Cell) (bound : ℕ) :=
  ∀ p : Worker, keep (.inl p)=false → (cleared done p).length≤bound

theorem next {s : Store FreshSetupEntryCm.Tape Cell} {b : T} {cap : ℕ} {w : Window}
    (k : NarrowFieldPacketRequestsCm.Kind)
    (ws : List Window) (prior new : List Cell) {done : Store Worker Cell} {coins : List Bool} {work bound : ℕ}
    (ran : (NarrowFieldShellPassCm.block k).Exec (readyWorker s w b cap) done coins work)
    (newRows : done NarrowFieldShellPassCm.output=new)
    (same : ∀ p,done (setupAt p)=s p) (bounds : done shellContext=tape b)
    (room : cleanup done bound) :
    ∃ paid, (lapKind k).Exec (place s b cap (w::ws) prior) (place s b cap ws (new++prior)) coins paid := by
  let pending := CorrectedBandTargetQueueCm.queue ws
  let clock := tape (NarrowGroupFramesCm.context none cap)
  let ready := bank (readyWorker s w b cap) pending prior clock
  let after := bank done pending prior clock
  let archived := bank (cleared done) pending (new++prior) clock
  have head := (header_read s b cap w ws prior).seq (cap_loaded s b cap w ws prior)
  have scanned := worker.drawRun ran (m:=ready) (s:=after) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|p) h
    · cases (h.symm.trans (worker.forward i (.inl i) rfl))
    · cases p <;> rfl)
  have save := gather.subrun (Wire.Cat.exec new prior) (m:=after) (s:=archived) (by
    intro i
    cases i <;> first | rfl | exact newRows.symm) (by
    intro i
    cases i
    · change []=(if NarrowFieldShellPassCm.output=NarrowFieldShellPassCm.output then []
        else done NarrowFieldShellPassCm.output)
      rw [ite_eq_left rfl]
    · rfl) (by
    rintro (i|i) off
    · by_cases h : i=NarrowFieldShellPassCm.output
      · subst i
        cases (off.symm.trans (gather.forward .x (.inl NarrowFieldShellPassCm.output) rfl))
      · change done i=(if i=NarrowFieldShellPassCm.output then [] else done i)
        rw [ite_eq_right h]
    · cases i <;> first | rfl | cases (off.symm.trans (gather.forward .out outputAt rfl)))
  have wipe := Sweep.exec keep archived bound (by
    rintro (p|p) off
    · exact room p off
    · cases p <;> cases off)
  have last : Sweep.retain keep archived=place s b cap ws (new++prior) := by
    funext i
    rcases i with ((((((p|q)|e)|u)|f)|((p|q)|(a|x)))|j)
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
  exact ⟨_,by simpa only [lapKind,List.nil_append,List.append_nil] using (head.draw.seq scanned).seq (save.seq wipe).draw⟩

inductive Trace (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (cap : ℕ) :
    List Window → List Cell → Stream → List Bool → Prop
  | done (fair : Stream) : Trace s b cap [] [] fair []
  | next {w : Window} {ws : List Window} {finished : Store Worker Cell} {new rest : List Cell}
      {fair : Stream} {first last : List Bool} {work bound : ℕ}
      (ran : (NarrowFieldShellPassCm.block .source).Exec (readyWorker s w b cap) finished first work)
      (rows : finished NarrowFieldShellPassCm.output=new)
      (setup : ∀ p,finished (setupAt p)=s p) (limits : finished shellContext=tape b)
      (clears : cleanup finished bound) (used : Draw.Covers fair 0 first)
      (later : Trace s b cap ws rest (Fair.drop first.length fair) last) :
      Trace s b cap (w::ws) (rest++new) fair (first++last)

theorem reached {s : Store FreshSetupEntryCm.Tape Cell} {b : T} {cap : ℕ} {ws : List Window} {out : List Cell}
    {fair : Stream} {coins : List Bool} (prior : List Cell) (ran : Trace s b cap ws out fair coins) :
    ∃ work, block.Exec (place s b cap ws prior) (place s b cap [] (out++prior)) coins work ∧
      Draw.Covers fair 0 coins := by
  suffices run : ∃ work, lap.Travel windowsAt (place s b cap ws prior)
      (place s b cap [] (out++prior)) coins work ∧ Draw.Covers fair 0 coins by
    obtain ⟨_,steps,coverage⟩ := run
    exact ⟨_,steps.exit rfl,coverage⟩
  induction ran generalizing prior with
  | done fair => exact ⟨0,Draw.Runs.refl _ _,trivial⟩
  | @next w ws finished new rest fair first last work bound ran rows setup limits clears used later ih =>
    obtain ⟨_,now⟩ := next .source ws prior new ran rows setup limits clears
    have head := now.travel (i:=windowsAt) (by
      change CorrectedBandTargetQueueCm.queue (w::ws)≠[]
      simp [CorrectedBandTargetQueueCm.queue,batch,Packing.segment])
    obtain ⟨_,tail,more⟩ := ih (new++prior)
    have coverage : Draw.Covers fair (0+first.length) last := by
      simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp more)
    exact ⟨_,by simpa only [lap,List.append_assoc] using head.trans tail,Draw.covers_append.mpr ⟨used,coverage⟩⟩

end NarrowShellWindowQueueCm

#print axioms NarrowShellWindowQueueCm.reached
