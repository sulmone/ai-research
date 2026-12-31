/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowShellWindowQueueCm
import all CorrectedBandTargetQueueCm
import all NarrowShellWindowQueueCm

public section

/-! Run every source window, then two shared bulk parity passes. -/
noncomputable section
namespace NarrowBandShellsCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open CompactSourceTemplateCm (Window)
open NarrowShellWindowQueueCm (place windowsAt outputAt capAt)
open TreeIO (tape)

set_option maxRecDepth 35000
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 150000

abbrev Band := NarrowShellWindowQueueCm.Tape
inductive Extra where
  | source | bulkWindow | bulkCap
  deriving DecidableEq
instance : Fintype Extra := ⟨{.source,.bulkWindow,.bulkCap},by intro i;cases i <;> simp⟩
abbrev Tape := Band ⊕ Extra
local instance : DecidableEq Tape := Classical.decEq _

def bank (band : Store Band Cell) (source template cap : List Cell) : Store Tape Cell
  | .inl i=>band i
  | .inr .source=>source
  | .inr .bulkWindow=>template
  | .inr .bulkCap=>cap

def sourceAt : Tape := .inr .source
@[expose] def bulkAt : Tape := .inl outputAt
@[expose] def bulkWindowAt : Tape := .inr .bulkWindow
@[expose] def bulkCapAt : Tape := .inr .bulkCap

private def source := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def save := Block.move bulkAt sourceAt (by nofun)
private def rearm := (Block.clear (.inl capAt : Tape)).seq (Block.copy bulkCapAt (.inl capAt) (by nofun))
private def copyWindow := Block.copy bulkWindowAt (.inl windowsAt) (by nofun)

private def even := (copyWindow.draw).seq (source.drawSub (NarrowShellWindowQueueCm.lapKind .evenBulk))
private def odd := (copyWindow.draw).seq (source.drawSub (NarrowShellWindowQueueCm.lapKind .oddBulk))
private def accept (v : View Tape Cell) := (v bulkWindowAt).isSome
private def idle := (Order.Control.one (fun (_ : View Tape Cell) _=>.stay)).draw

def sources := (source.drawSub NarrowShellWindowQueueCm.block).seq (save.seq rearm).draw

def block := sources.seq
  (Draw.Block.choose accept (even.seq odd) idle)

@[expose] def context (cap : ℕ) := tape (NarrowGroupFramesCm.context none cap)
@[expose] def window (bulk : Option Window) := bulk.elim [] (fun w=>CorrectedBandTargetQueueCm.queue [w])

def start (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (sourceCap bulkCap : ℕ)
    (windows : List Window) (bulk : Option Window) : Store Tape Cell :=
  bank (place s b sourceCap windows []) [] (window bulk) (context bulkCap)

def done (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (bulkCap : ℕ)
    (bulk : Option Window) (source result : List Cell) : Store Tape Cell :=
  bank (place s b bulkCap [] result) source (window bulk) (context bulkCap)

private theorem copy_window (s : Store FreshSetupEntryCm.Tape Cell) (b : T) (cap : ℕ)
    (w : Window) (rows out : List Cell) :
    copyWindow.Exec (done s b cap (some w) rows out)
      (bank (place s b cap [w] out) rows (window (some w)) (context cap))
      (3*(window (some w)).length+4) := by
  apply Block.copy_exec bulkWindowAt (.inl windowsAt) (by nofun) rfl rfl rfl
  rintro ((p|i)|q) off
  · rfl
  · cases i <;> first | rfl | exact (off rfl).elim
  · cases q <;> rfl

theorem prepared {s : Store FreshSetupEntryCm.Tape Cell} {b : T} {sourceCap : ℕ}
    {ws : List Window} {rows : List Cell} {w : Stream} {coins : List Bool}
    (bulk : Option Window) (cap : ℕ) (got : NarrowShellWindowQueueCm.Trace s b sourceCap ws rows w coins) :
    ∃ paid, sources.Exec (start s b sourceCap cap ws bulk) (done s b cap bulk rows []) coins paid ∧
      Draw.Covers w 0 coins := by
  let seed := window bulk
  let stored := bank (place s b sourceCap [] rows) [] seed (context cap)
  let separated := bank (place s b sourceCap [] []) rows seed (context cap)
  let erased := bank (NarrowShellWindowQueueCm.bank (NarrowShellWindowQueueCm.blankWorker s b) [] [] [])
    rows seed (context cap)
  let ready := done s b cap bulk rows []
  obtain ⟨_,ran,fair⟩ := NarrowShellWindowQueueCm.reached [] got
  rw [List.append_nil] at ran
  have storedRun := source.drawRun ran (m:=start s b sourceCap cap ws bulk) (s:=stored) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|e) off
    · cases (off.symm.trans (source.forward i (.inl i) rfl))
    · cases e <;> rfl)
  have saved : save.Exec stored separated (4*rows.length+7) :=
    Block.move_exec (m:=stored) (s:=separated) (a:=rows) bulkAt sourceAt (by nofun) rfl rfl rfl rfl (by
      rintro ((p|i)|q) x y
      · rfl
      · cases i <;> first | rfl | exact (x rfl).elim
      · cases q <;> first | rfl | exact (y rfl).elim)
  have clean : (Block.clear (.inl capAt : Tape)).Exec separated erased ((context sourceCap).length+2) :=
    Block.clear_exec (m:=separated) (s:=erased) (a:=context sourceCap) _ rfl rfl (by
      rintro ((p|i)|q) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases q <;> rfl)
  have install : (Block.copy bulkCapAt (.inl capAt) (by nofun)).Exec erased ready (3*(context cap).length+4) :=
    Block.copy_exec (m:=erased) (s:=ready) (a:=context cap) bulkCapAt (.inl capAt) (by nofun) rfl rfl rfl (by
      rintro ((p|i)|q) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases q <;> rfl)
  exact ⟨_,by simpa only [sources,rearm,List.append_nil] using storedRun.seq (saved.seq (clean.seq install)).draw,fair⟩

private theorem parity {s : Store FreshSetupEntryCm.Tape Cell} {b : T} {cap : ℕ}
    (k : NarrowFieldPacketRequestsCm.Kind) (w : Window) (src prior new : List Cell) {bits : List Bool} {work : ℕ}
    (ran : (NarrowShellWindowQueueCm.lapKind k).Exec (place s b cap [w] prior)
      (place s b cap [] (new++prior)) bits work) :
    (copyWindow.draw.seq (source.drawSub (NarrowShellWindowQueueCm.lapKind k))).Exec
      (done s b cap (some w) src prior) (done s b cap (some w) src (new++prior))
      bits (3*(window (some w)).length+4+1+work) := by
  let ready := bank (place s b cap [w] prior) src (window (some w)) (context cap)
  have mounted := source.drawRun ran (m:=ready) (s:=done s b cap (some w) src (new++prior))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|i) off
      · cases (off.symm.trans (source.forward p (.inl p) rfl))
      · cases i <;> rfl)
  simpa only [List.nil_append] using (copy_window s b cap w src prior).draw.seq mounted

theorem reached {s : Store FreshSetupEntryCm.Tape Cell} {b : T} {sourceCap cap : ℕ}
    {ws : List Window} {rows ev od : List Cell} {fair : Stream} {first second third : List Bool}
    (bulk : Window) (read : NarrowShellWindowQueueCm.Trace s b sourceCap ws rows fair first)
    {workEven workOdd : ℕ}
    (evenRun : (NarrowShellWindowQueueCm.lapKind .evenBulk).Exec (place s b cap [bulk] [])
      (place s b cap [] (ev++[])) second workEven)
    (oddRun : (NarrowShellWindowQueueCm.lapKind .oddBulk).Exec (place s b cap [bulk] (ev++[]))
      (place s b cap [] (od++(ev++[]))) third workOdd)
    (secondFair : Draw.Covers (Fair.drop first.length fair) 0 second)
    (thirdFair : Draw.Covers (Fair.drop (first++second).length fair) 0 third) :
    ∃ work, block.Exec (start s b sourceCap cap ws (some bulk)) (done s b cap (some bulk) rows (od++ev))
      (first++(second++third)) work ∧ Draw.Covers fair 0 (first++(second++third)) := by
  obtain ⟨_,sourcesRun,firstFair⟩ := prepared (some bulk) cap read
  have a := parity .evenBulk bulk rows [] ev evenRun
  have c := parity .oddBulk bulk rows (ev++[]) od oddRun
  have good : accept (peek (done s b cap (some bulk) rows []))=true := by
    change (CorrectedBandTargetQueueCm.queue [bulk]).head?.isSome=true
    simp [CorrectedBandTargetQueueCm.queue,batch,Packing.segment]
  have bulkRun := Draw.Block.choose_yes (cond:=accept) (D:=idle) good (a.seq c)
  have middle : Draw.Covers fair (0+first.length) second := by
    simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp secondFair)
  have endFair : Draw.Covers fair (0+(first++second).length) third := by
    simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp thirdFair)
  have fairBoth := Draw.covers_append.mpr ⟨Draw.covers_append.mpr ⟨firstFair,middle⟩,endFair⟩
  exact ⟨_,by simpa only [block,even,odd,List.append_nil] using sourcesRun.seq bulkRun,
    by simpa only [List.append_assoc] using fairBoth⟩

end NarrowBandShellsCm

#print axioms NarrowBandShellsCm.reached
