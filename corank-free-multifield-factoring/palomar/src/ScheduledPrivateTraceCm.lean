module

public import ScheduledPrivateReceiptCm
public import BitTapePreHitMainLoader
public import BitTapeDFSLoop
import all BitTapePreHitMainLoader
import all BitTapeDFSLoop
import all ScheduledChronologicalPrivateCm
import all ScheduledPrivateReceiptCm

public section

/-! Read one serialized boot tree per raw slot. Both a kept row and a
skipped row advance the raw position and pass on the actual unread bits. -/
noncomputable section
namespace ScheduledPrivateTraceCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps Counts)
open MainPrivateScreenReports (State initial)
open ConfigurablePrivateScreensCm (scan)
open BitTape.PreHit.Main

set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {N k : ℕ}

structure Visit (I : Reduced N) where
  remaining : ℕ
  launched : ℕ
  counts : Counts
  draw : Reduced N
  row : PrivateChronological.Row N
  endpoint : BitTape.Private.Endpoint.result I draw = .accepted row
  positive : 0 < row.endpoint.a
  fits : row.endpoint.a ≤ N
  response : Option (State row.endpoint.a)
  parityWidth : ℕ
  columnsFit : ∀ s, response = some s →
    ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ parityWidth

@[expose] def Visit.kept {I : Reduced N} (v : Visit I) := v.response.map (TenScreenLiveParityCm.row v.row)

@[expose] def kept {I : Reduced N} (visits : List (Visit I)) := visits.filterMap Visit.kept

@[expose] def rawTree (I : Reduced N) (ctx : T) (caps : Caps) (remaining launched : ℕ) (counts : Counts) : T :=
  BitTape.Private.Capture.Slot.model N ctx (.ofAccepted I) caps (remaining+1) launched counts

@[expose] def rawFrame (tree : T) : List Cell := (TreeIO.tape tree).reverse ++ [.sep]

def Visit.boot {I : Reduced N} (v : Visit I) (ctx : T) (caps : Caps) : T :=
  rawTree I ctx caps v.remaining v.launched v.counts

def Visit.frame {I : Reduced N} (v : Visit I) (ctx : T) (caps : Caps) : List Cell :=
  rawFrame (v.boot ctx caps)

def jobs {I : Reduced N} (ctx : T) (caps : Caps) (visits : List (Visit I)) :=
  visits.flatMap (fun v => v.frame ctx caps)

/-- Every step records the actual class-reader and screen-reader suffixes.
Skipped rows appear in the trace even though they append no sparse row. -/
inductive Trace (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k : ℕ) (I : Reduced N) (caps : Caps) :
    List (Visit I) → List Bool → List Bool → Prop
  | done (bits : List Bool) : Trace rh grh k I caps [] bits bits
  | step {v : Visit I} {vs : List (Visit I)} {before middle tail after : List Bool}
      (eligible : v.counts.rows < caps.rows) (margin : BitXUncut.margin N ≤ middle.length)
      (sample : BitTape.Private.DrawCode.cursor rh grh k N before = (some v.draw, middle))
      (report : scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (initial v.row.endpoint.a v.positive) middle = some (v.response, tail))
      (rest : Trace rh grh k I caps vs tail after) : Trace rh grh k I caps (v::vs) before after

abbrev Tape := ScheduledChronologicalPrivateCm.Tape ⊕ Bool

private def slot : Tape := .inl (.inl (.inl (.inl .x)))
private def flag : Tape := .inl (.inl (.inl (.inl .second)))
private def schedule : Tape := .inl (.inl (.inl (.inr false)))
private def source : Tape := .inr false
private def modulus : Tape := .inr true

@[expose] def bank (v : Store ScheduledChronologicalPrivateCm.Tape Cell) (todo fixedN : List Cell) : Store Tape Cell
  | .inl i => v i
  | .inr false => todo
  | .inr true => fixedN

private def scratch : Store Pair.Port Cell := Pair.setup [] [] [] [.bit true]

private def localTapes (x flagTape calendar : List Cell) (rows : List TenScreenPrivateParityCm.Row) :
    Store ScheduledChronologicalPrivateCm.Tape Cell :=
  ScheduledChronologicalPrivateCm.bank
    (TenScreenScheduledSlotCm.bank
      (TenScreenLiveSlotCm.bank (Pair.setup x [] [] flagTape) calendar []) scratch)
    (ChronologicalPrivateSlotCm.privateStream rows).reverse

def station (N : ℕ) (now : Bool) (rows : List TenScreenPrivateParityCm.Row) :
    Store ScheduledChronologicalPrivateCm.Tape Cell :=
  localTapes (if now then [] else TreeIO.tape .nil) (if now then [.bit true] else [])
    (TreeIO.tape (TenScreenNumericCm.schedule N)) rows

private theorem station_yes (N : ℕ) (rows : List TenScreenPrivateParityCm.Row) :
    station N true rows = ScheduledChronologicalPrivateCm.returnBank N rows := by
  funext i
  rcases i with (((p|(_|_))|q)|_)
  · cases p <;> rfl
  · rfl
  · rfl
  · cases q <;> rfl
  · rfl

private theorem station_no (N : ℕ) (rows : List TenScreenPrivateParityCm.Row) :
    station N false rows = ScheduledPrivateReceiptCm.Single.skippedScheduled N rows := by
  funext i
  rcases i with (((p|(_|_))|q)|_)
  · cases p <;> rfl
  · rfl
  · rfl
  · cases q <;> rfl
  · rfl

private def frameLink : Link Loader.Reg Tape where
  toSlot | .src => some source | .rows => some slot | _ => none
  fromSlot | .inr false => some .src | .inl (.inl (.inl (.inl .x))) => some .rows | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((((i|_)|_)|_))|(_|_)) j h
    · cases i <;> cases h; rfl
    · cases h
    · cases h
    · cases h
    · cases h; rfl
    · cases h

private def load := frameLink.subcall (Loader.read .rows)
private def copyModulus := Block.copy modulus schedule (by decide)
private def readyTag := Order.Control.one (fun (_ : View Tape Cell) i =>
  if i = flag then .push (.bit true) else .stay)

private def boot := (((((Block.clear slot).seq (Block.clear flag)).seq (Block.clear schedule)).seq
  load).seq copyModulus).seq readyTag

private def runLink : Link ScheduledChronologicalPrivateCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def step := boot.draw.seq (runLink.drawSub ScheduledChronologicalPrivateCm.block)
def block := step.again source

private theorem treeClean (x : T) : Cell.sep ∉ TreeIO.tape x := by
  simp [TreeIO.tape, bits]

private def bootFee (N : ℕ) (now : Bool) (tree : T) :=
  (if now then [] else TreeIO.tape .nil).length + 2 + 1 +
    (if now then [Cell.bit true] else []).length + 2 + 1 +
    (TreeIO.tape (TenScreenNumericCm.schedule N)).length + 2 + 1 +
    ((TreeIO.tape tree).length + 1) + 1 + (3 * (TreeIO.tape (num N)).length + 4) + 1 + 1

private theorem reloadAt (I : Reduced N) (ctx : T) (caps : Caps) (remaining launched : ℕ) (counts : Counts)
    (now : Bool) (rows : List TenScreenPrivateParityCm.Row) (tail : List Cell) :
    boot.Exec
      (bank (station N now rows) (rawFrame (rawTree I ctx caps remaining launched counts) ++ tail)
        (TreeIO.tape (num N)))
      (bank (ScheduledChronologicalPrivateCm.initialBank ctx I caps remaining launched counts rows)
        tail (TreeIO.tape (num N))) (bootFee N now (rawTree I ctx caps remaining launched counts)) := by
  let x := if now then [] else TreeIO.tape .nil
  let f := if now then [Cell.bit true] else []
  let scheduleTape := TreeIO.tape (TenScreenNumericCm.schedule N)
  let count := TreeIO.tape (num N)
  let tree := rawTree I ctx caps remaining launched counts
  let body := TreeIO.tape tree
  let todo := rawFrame tree ++ tail
  let state := fun a b c s => bank (localTapes a b c rows) s count
  have clearX := Block.clear_exec (m := state x f scheduleTape todo)
    (s := state [] f scheduleTape todo) slot (a := x) rfl rfl (by
      rintro (((((i|b)|_)|_))|o) h
      · cases i <;> first | rfl | exact (h rfl).elim
      · cases b <;> rfl
      · rfl
      · rfl
      · cases o <;> rfl)
  have clearF := Block.clear_exec (m := state [] f scheduleTape todo)
    (s := state [] [] scheduleTape todo) flag (a := f) rfl rfl (by
      rintro (((((i|b)|_)|_))|o) h
      · cases i <;> first | rfl | exact (h rfl).elim
      · cases b <;> rfl
      · rfl
      · rfl
      · cases o <;> rfl)
  have clearS := Block.clear_exec (m := state [] [] scheduleTape todo)
    (s := state [] [] [] todo) schedule (a := scheduleTape) rfl rfl (by
      rintro (((((i|b)|_)|_))|o) h
      · rfl
      · cases b <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl
      · cases o <;> rfl)
  have shape : todo = body.reverse ++ .sep :: tail := by simp [todo, body, rawFrame, List.append_assoc]
  have step := Loader.pop .rows (by decide)
    (Loader.bank todo [] [] [] [] [] [] []) (Loader.bank tail [] body [] [] [] [] []) body tail
    (treeClean tree) shape rfl rfl rfl
    (by intro i h g; cases i <;> first | rfl | exact (h rfl).elim | exact (g rfl).elim)
  have loaded := frameLink.subrun step (m := state [] [] [] todo) (s := state body [] [] tail)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((((i|b)|_)|_))|(_|_)) h
      · cases i <;> first | rfl | cases h
      · cases b <;> rfl
      · rfl
      · rfl
      · cases h
      · rfl)
  have numeric := Block.copy_exec (m := state body [] [] tail) (s := state body [] count tail)
    modulus schedule (by decide) (a := count) rfl rfl rfl (by
      rintro (((((i|b)|_)|_))|o) h
      · rfl
      · cases b <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl
      · cases o <;> rfl)
  have tag := Order.Control.exec (m := state body [] count tail) (s := state body [.bit true] count tail)
    (fun (_ : View Tape Cell) i => if i = flag then .push (.bit true) else .stay)
    (by
      rintro (((((i|b)|_)|_))|(_|_))
      · cases i <;> rfl
      · cases b <;> rfl
      · rfl
      · rfl
      · rfl
      · rfl)
  have exactStart : state body [.bit true] count tail =
      bank (ScheduledChronologicalPrivateCm.initialBank ctx I caps remaining launched counts rows) tail count := by
    funext i
    rcases i with (((((j|b)|j)|u))|(_|_))
    · cases j <;> rfl
    · cases b <;> rfl
    · cases j <;> rfl
    · rfl
    · rfl
    · rfl
  rw [exactStart] at tag
  have all := (((((clearX.seq clearF).seq clearS).seq loaded).seq numeric).seq tag)
  simpa only [boot, bootFee, readyTag, scheduleTape, count, body, state, station, todo, x, f,
    load, copyModulus, Nat.add_assoc] using all

/-- Execute one raw slot on its actual suffix. The compact private
prefix grows only when the screen reports a retained factorization. -/
theorem visit_exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {I : Reduced N} {caps : Caps} (v : Visit I) (eligible : v.counts.rows < caps.rows)
    {before middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N before = (some v.draw, middle))
    (report : scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
      (initial v.row.endpoint.a v.positive) middle = some (v.response, tail))
    (now : Bool) (rows : List TenScreenPrivateParityCm.Row) (rest : List Cell) :
    ∃ used work, before = used ++ tail ∧ step.Exec
      (bank (station N now rows) (v.frame ctx caps ++ rest) (TreeIO.tape (num N)))
      (bank (station N v.response.isSome (rows ++ v.kept.toList)) rest (TreeIO.tape (num N))) used work := by
  have ready := reloadAt I ctx caps v.remaining v.launched v.counts now rows rest
  have finish {used work} {post : Store ScheduledChronologicalPrivateCm.Tape Cell}
      (run : ScheduledChronologicalPrivateCm.block.Exec
        (ScheduledChronologicalPrivateCm.initialBank ctx I caps v.remaining v.launched v.counts rows) post used work) :
      step.Exec (bank (station N now rows) (v.frame ctx caps ++ rest) (TreeIO.tape (num N)))
        (bank post rest (TreeIO.tape (num N))) used (bootFee N now (v.boot ctx caps)+1+work) := by
    have lifted := runLink.drawRun run
      (m := bank (ScheduledChronologicalPrivateCm.initialBank ctx I caps v.remaining v.launched v.counts rows)
        rest (TreeIO.tape (num N))) (s := bank post rest (TreeIO.tape (num N)))
      (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
    simpa only [step, List.nil_append, Visit.frame, Visit.boot] using ready.draw.seq lifted
  cases response : v.response with
  | none =>
    rw [response] at report
    obtain ⟨used,work,suffix,skipped⟩ := ScheduledPrivateReceiptCm.Single.skip rh grh odd installed ctx key
      I v.draw caps v.remaining v.launched v.counts eligible v.row v.endpoint v.positive v.fits margin sample report rows
    have run := finish skipped
    exact ⟨used,_,suffix,by simpa only [Visit.kept,response,Option.map_none,Option.toList_none,
      List.append_nil,Option.isSome_none,station_no] using run⟩
  | some s =>
    rw [response] at report
    obtain ⟨used,work,suffix,accepted⟩ := ScheduledChronologicalPrivateCm.accept rh grh odd installed ctx key
      I v.draw caps v.remaining v.launched v.counts eligible v.row v.endpoint v.positive v.fits margin sample s report
      v.parityWidth (v.columnsFit s response) rows
    have run := finish accepted
    exact ⟨used,_,suffix,by simpa only [Visit.kept,response,Option.map_some,Option.toList_some,
      Option.isSome_some,station_yes] using run⟩

private theorem travel (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {I : Reduced N} {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh k I caps vs before after)
    (now : Bool) (rows : List TenScreenPrivateParityCm.Row) :
    ∃ last used work, before = used ++ after ∧ step.Travel source
      (bank (station N now rows) (jobs ctx caps vs) (TreeIO.tape (num N)))
      (bank (station N last (rows ++ kept vs)) [] (TreeIO.tape (num N))) used work := by
  induction trace generalizing now rows with
  | done bits =>
    refine ⟨now,[],0,rfl,?_⟩
    simp only [jobs, kept, List.flatMap_nil, List.filterMap_nil, List.append_nil]
    exact Draw.Runs.refl _ _
  | @step v vs before middle tail after eligible margin sample report rest ih =>
    obtain ⟨used,work,exact,one⟩ := visit_exec rh grh odd installed ctx key v eligible margin sample report
      now rows (jobs ctx caps vs)
    obtain ⟨last,more,debit,returned,all⟩ := ih v.response.isSome (rows ++ v.kept.toList)
    have h : bank (station N now rows) (v.frame ctx caps ++ jobs ctx caps vs) (TreeIO.tape (num N)) source ≠ [] := by
      change (v.frame ctx caps ++ jobs ctx caps vs) ≠ []
      simp [Visit.frame, rawFrame, List.append_assoc]
    have lists : rows ++ kept (v::vs) = (rows ++ v.kept.toList) ++ kept vs := by
      cases h : v.kept <;> simp [kept,h,List.append_assoc]
    have replay := (one.travel h).trans all
    refine ⟨last, used ++ more, work + 2 + debit, ?_, ?_⟩
    · rw [exact,returned,List.append_assoc]
    · rw [lists]
      change step.Travel source
        (bank (station N now rows) (v.frame ctx caps ++ jobs ctx caps vs) (TreeIO.tape (num N)))
        _ _ _
      exact replay

/-- Every raw job has one physical lap, and the sparse tape contains
exactly the retained rows in original chronological order. -/
theorem run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {I : Reduced N} {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh k I caps vs before after)
    (now : Bool) (rows : List TenScreenPrivateParityCm.Row) :
    ∃ last used work, before = used ++ after ∧ block.Exec
      (bank (station N now rows) (jobs ctx caps vs) (TreeIO.tape (num N)))
      (bank (station N last (rows ++ kept vs)) [] (TreeIO.tape (num N))) used work := by
  obtain ⟨last,used,paid,exact,laps⟩ := travel rh grh odd installed ctx key trace now rows
  exact ⟨last,used,paid+1,exact,laps.exit rfl⟩


/-- A raw index identifies the actual class draw on the correctly
advanced suffix, including indices whose screen retained no row. -/
theorem reached_draw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {I : Reduced N} {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh k I caps vs before after) (slotIndex : Fin vs.length) :
    let v := vs.get slotIndex
    ∃ consumed input middle tail, before = consumed ++ input ∧
      BitTape.Private.DrawCode.cursor rh grh k N input = (some v.draw, middle) ∧
      scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (initial v.row.endpoint.a v.positive) middle = some (v.response, tail) := by
  induction trace with
  | done bits => exact slotIndex.elim0
  | @step v vs before middle tail after eligible margin sample report rest ih =>
    refine Fin.cases ?_ (fun i => ?_) slotIndex
    · exact ⟨[],before,middle,tail,rfl,sample,report⟩
    · obtain ⟨already,entry,inside,suffix,found,read,screen⟩ := ih i
      obtain ⟨used,_,split,_⟩ := visit_exec rh grh odd installed ctx key v eligible margin sample report false [] []
      exact ⟨used++already,entry,inside,suffix,by rw [split,found,List.append_assoc],read,screen⟩

end ScheduledPrivateTraceCm

#print axioms ScheduledPrivateTraceCm.visit_exec
#print axioms ScheduledPrivateTraceCm.run

#print axioms ScheduledPrivateTraceCm.reached_draw
