module

public import FullPrivateParityCm
public import ScheduledPrivateFactorCm
public import Batteries.Tactic.OpenPrivate
public import TenScreenLiveSlotCm
import all TenScreenLiveSlotCm
public import TenScreenLiveParityCm
import all TenScreenLiveParityCm
public import ChronologicalPrivateSlotCm
import all ChronologicalPrivateSlotCm
public import ScheduledChronologicalPrivateCm
import all ScheduledChronologicalPrivateCm
public import TenScreenScheduledSlotCm
import all TenScreenScheduledSlotCm
import all FullPrivateParityCm
import all ScheduledPrivateFactorCm

public section

/-! Store the full reached ten-screen exponent record with each private
row. The schedule, chronological framing, scalar and sparse parity stay
compatible with the existing collector. -/
noncomputable section
namespace ScheduledFullPrivateSlotCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (Window windowsTree scan)
open BitTape.Private.Capture.Slot (accept model classify discovered)

set_option maxRecDepth 28000
set_option maxHeartbeats 700000

variable {N k : ℕ}

@[expose] def row (r : PrivateChronological.Row N) (s : State r.endpoint.a) :=
  FullPrivateParityCm.augmented (TenScreenLiveParityCm.row r s)

theorem scalar (r : PrivateChronological.Row N) (s : State r.endpoint.a) (ctx : T) :
    Within T.arg.fst.snd.fst (.pair (row r s).original ctx) (residue N r.scalar) 5 :=
  Within.arg.left.right.left

theorem factors (r : PrivateChronological.Row N) (s : State r.endpoint.a) (ctx : T) :
    Within T.arg.snd (.pair (row r s).original ctx) (BitYPrivate.factorsTree s.factors) 3 :=
  Within.arg.right

theorem parity_eq (r : PrivateChronological.Row N) (s : State r.endpoint.a) :
    TenScreenPrivateParityCm.publicRow (row r s).factors =
      TenScreenPrivateParityCm.publicRow s.factors := by rfl

namespace Live

open TenScreenLiveSlotCm (Tape bank boot)
open private pairLink flagCode flag_run attach attach_run retain slotFlag from TenScreenLiveSlotCm
open private active present from TenScreenLiveParityCm

private def writer := (Order.Control.one active).seq (pairLink.subcall FullPrivateParityCm.block)
private def fromScreen := Draw.Block.choose present writer.draw retain
private def screened := (attach.draw.seq (pairLink.drawSub TenScreenPrivateSlotCm.block)).seq fromScreen

def block : Draw.Block Tape :=
  ((pairLink.drawSub classify).seq (pairLink.subcall (TreeIO.body flagCode)).draw).seq
    (Draw.Block.choose slotFlag screened retain)

private theorem wrote (r : PrivateChronological.Row N) (s : State r.endpoint.a)
    (schedule : T) (width : ℕ)
    (fit : ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width) :
    ∃ work, fromScreen.Exec
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r (some s)) false) (TreeIO.tape schedule) [])
      (bank (TreeIO.state (TenScreenPrivateParityCm.result (row r s)) true) (TreeIO.tape schedule) []) [] work := by
  let original := TenScreenLiveParityCm.row r s
  let start := bank (TreeIO.state (TenScreenPrivateParityCm.input original) false) (TreeIO.tape schedule) []
  let activeState := bank (TreeIO.state (TenScreenPrivateParityCm.input original) true) (TreeIO.tape schedule) []
  let done := bank (TreeIO.state (TenScreenPrivateParityCm.result (row r s)) true) (TreeIO.tape schedule) []
  have enable := Order.Control.exec active start activeState (by
    rintro (i|b)
    · cases i <;> rfl
    · cases b <;> rfl)
  obtain ⟨_, executed⟩ := FullPrivateParityCm.physical original width fit
  have emitted := pairLink.subrun executed (m := activeState) (s := done)
    (fun _ => rfl) (fun _ => rfl) (by rintro (i|b) z; cases z; cases b <;> rfl)
  have seen : present (peek start) = true := rfl
  exact ⟨_, Draw.Block.choose_yes (D := retain) (cond := present) seen (enable.seq emitted).draw⟩

private theorem skipped (schedule : T) :
    let stop := bank (TreeIO.state .nil false) (TreeIO.tape schedule) []
    fromScreen.Exec stop stop [] (0+1+2) := by
  intro stop
  exact Draw.Block.choose_no (P := writer.draw) (cond := present) rfl
    ((Sweep.exec (fun _ : Tape => true) stop 0 (by simp)).draw)

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (result : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    {response : Option (State r.endpoint.a)}
    (report : scan rh grh N (List.ofFn windows) (initial r.endpoint.a positive) middle = some (response, tail))
    (width : ℕ) (columnFit : ∀ s, response = some s →
      ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width) :
    let data := response.elim T.nil (fun s => TenScreenPrivateParityCm.result (row r s))
    ∃ used work, coins = used ++ tail ∧
      block.Exec (boot ctx I caps h b counts windows)
        (bank (TreeIO.state data response.isSome) (TreeIO.tape (windowsTree (List.ofFn windows))) []) used work := by
  intro data
  let schedule := windowsTree (List.ofFn windows)
  let old := model N ctx (.ofAccepted I) caps (h+1) b counts
  let success := accept old r
  obtain ⟨first, used, sampled⟩ := BitTape.Private.Capture.Slot.class_exec rh grh odd installed ctx key
    I J caps h b counts eligible margin sample
  rw [result] at sampled
  obtain ⟨second, _, remaining, scanned⟩ := TenScreenPrivateSlotCm.run rh grh ctx (.ofAccepted I)
    caps (h+1) b counts r positive fits windows report
  have picked := pairLink.drawRun sampled (m := boot ctx I caps h b counts windows)
    (s := bank (TreeIO.state success true) (TreeIO.tape schedule) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (i|b) z; cases z; cases b <;> rfl)
  have screening := pairLink.drawRun scanned
    (m := bank (TreeIO.state (.pair success schedule) true) (TreeIO.tape schedule) [])
    (s := bank (TreeIO.state (TenScreenPrivateSlotCm.output r response) false) (TreeIO.tape schedule) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (i|b) z; cases z; cases b <;> rfl)
  have flag := pairLink.subrun (TreeIO.one (flag_run old (BitYPrivate.rowTree r) true))
    (m := bank (TreeIO.state success true) (TreeIO.tape schedule) [])
    (s := bank (TreeIO.state success true) (TreeIO.tape schedule) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (i|b) z; cases z; cases b <;> rfl)
  have filled : ∃ work, fromScreen.Exec
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r response) false) (TreeIO.tape schedule) [])
      (bank (TreeIO.state data response.isSome) (TreeIO.tape schedule) []) [] work := by
    cases response with
    | none => exact ⟨_, skipped schedule⟩
    | some s => exact wrote r s schedule width (columnFit s rfl)
  obtain ⟨_, reached⟩ := filled
  have mounted := ((attach_run success schedule).draw.seq screening).seq reached
  rw [List.nil_append, List.append_nil] at mounted
  have go := Draw.Block.choose_yes (D := retain) (cond := slotFlag) rfl mounted
  have all := (picked.seq flag.draw).seq go
  rw [List.append_nil] at all
  exact ⟨first++second, _, by rw [used, remaining, List.append_assoc], all⟩

theorem factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d)
    (windows : Fin 10 → Window) {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, tail)) :
    let found := discovered (model N ctx (.ofAccepted I) caps (h+1) b counts) d
    ∃ used work, coins = used ++ tail ∧ block.Exec (boot ctx I caps h b counts windows)
      (bank (TreeIO.state found false) (TreeIO.tape (windowsTree (List.ofFn windows))) []) used work := by
  intro found
  let schedule := TreeIO.tape (windowsTree (List.ofFn windows))
  let stop := bank (TreeIO.state found false) schedule []
  obtain ⟨used, split, sampled⟩ := BitTape.Private.Capture.Slot.class_exec rh grh odd installed ctx key
    I J caps h b counts eligible margin sample
  rw [got] at sampled
  have picked := pairLink.drawRun sampled (m := boot ctx I caps h b counts windows)
    (s := bank (TreeIO.state found true) schedule [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (i|b) z; cases z; cases b <;> rfl)
  have clear := pairLink.subrun
    (TreeIO.one (flag_run (model N ctx (.ofAccepted I) caps (h+1) b counts) (num d) false))
    (m := bank (TreeIO.state found true) schedule []) (s := stop)
    (fun _ => rfl) (fun _ => rfl) (by rintro (i|b) z; cases z; cases b <;> rfl)
  have stay := (Sweep.exec (fun _ : Tape => true) stop 0 (by simp)).draw
  have stopNow := Draw.Block.choose_no (P := screened) (cond := slotFlag) rfl stay
  have all := (picked.seq clear.draw).seq stopNow
  rw [List.append_nil,List.append_nil] at all
  exact ⟨used, _, split, all⟩

end Live

namespace Chronological

open ChronologicalPrivateSlotCm (Tape bank output privateStream committed)
open private slotLink retained appended halt write from ChronologicalPrivateSlotCm

private def appendIfKept := Draw.Block.choose retained appended halt

def block := (slotLink.drawSub Live.block).seq appendIfKept

@[expose] def returnBank (windows : Fin 10 → Window) (rs : List TenScreenPrivateParityCm.Row)
    (r : PrivateChronological.Row N) (response : Option (State r.endpoint.a)) : Store Tape Cell :=
  response.elim (output windows .nil false rs) (fun s => committed windows (rs ++ [row r s]))

private theorem preserveTape (windows : Fin 10 → Window) (result : T) (rs : List TenScreenPrivateParityCm.Row) :
    appendIfKept.Exec (output windows result false rs) (output windows result false rs) [] 3 := by
  let stop := output windows result false rs
  have stay : halt.Exec stop stop [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (P := appended) (cond := retained) rfl stay

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    {response : Option (State r.endpoint.a)}
    (report : scan rh grh N (List.ofFn windows) (initial r.endpoint.a positive) middle = some (response, tail))
    (width : ℕ) (columnFit : ∀ s, response = some s →
      ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width)
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
        (returnBank windows rs r response) used work := by
  obtain ⟨used,_,split,reached⟩ := Live.accepted rh grh odd installed ctx key I J caps h b counts eligible
    r endpoint positive fits windows margin sample report width columnFit
  let data := response.elim T.nil (fun s => TenScreenPrivateParityCm.result (row r s))
  let start := bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse
  let step := output windows data response.isSome rs
  have mounted := slotLink.drawRun reached (m := start) (s := step)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) e <;> first | rfl | cases e)
  have keep : ∃ work, appendIfKept.Exec step (returnBank windows rs r response) [] work := by
    cases response with
    | none => exact ⟨_, preserveTape windows .nil rs⟩
    | some s => exact ⟨_, write windows rs (row r s)⟩
  obtain ⟨_, done⟩ := keep
  exact ⟨used, _, split, by simpa only [block, List.append_nil] using mounted.seq done⟩

theorem factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d)
    (windows : Fin 10 → Window) {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, tail))
    (rs : List TenScreenPrivateParityCm.Row) :
    let found := discovered (model N ctx (.ofAccepted I) caps (h+1) b counts) d
    ∃ used work, coins = used ++ tail ∧
      block.Exec (bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
        (output windows found false rs) used work := by
  intro found
  obtain ⟨used,_,split,reached⟩ := Live.factor rh grh odd installed ctx key I J caps h b counts eligible
    d got windows margin sample
  have mounted := slotLink.drawRun reached
    (m := bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
    (s := output windows found false rs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) e <;> first | rfl | cases e)
  exact ⟨used,_,split,by
    simpa only [block,List.append_nil] using mounted.seq (preserveTape windows found rs)⟩

end Chronological

open ScheduledChronologicalPrivateCm (Tape initialBank)
open private scheduler collector from ScheduledChronologicalPrivateCm
open private numericLink scratch install from TenScreenScheduledSlotCm

def block :=
  (scheduler.subcall (numericLink.subcall TenScreenNumericCm.block)).draw.seq
    (collector.drawSub Chronological.block)

private def returned (s : Store ChronologicalPrivateSlotCm.Tape Cell) : Store Tape Cell :=
  ScheduledChronologicalPrivateCm.bank (TenScreenScheduledSlotCm.bank (fun i => s (.inl i)) scratch) (s (.inr ()))

def responseBank (N : ℕ) (rs : List TenScreenPrivateParityCm.Row)
    (r : PrivateChronological.Row N) (response : Option (State r.endpoint.a)) : Store Tape Cell :=
  returned (Chronological.returnBank (TenScreenNumericCm.window N) rs r response)

private theorem from_schedule (ctx : T) (I : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (rs : List TenScreenPrivateParityCm.Row) {target : Store ChronologicalPrivateSlotCm.Tape Cell}
    {used : List Bool} {work : ℕ}
    (reached : Chronological.block.Exec
      (ChronologicalPrivateSlotCm.bank (TenScreenLiveSlotCm.boot ctx I caps h b counts (TenScreenNumericCm.window N))
        (ChronologicalPrivateSlotCm.privateStream rs).reverse) target used work) :
    block.Exec (initialBank ctx I caps h b counts rs) (returned target) used (TenScreenNumericCm.price N+1+work) := by
  let live := TenScreenLiveSlotCm.boot ctx I caps h b counts (TenScreenNumericCm.window N)
  let ledger := (ChronologicalPrivateSlotCm.privateStream rs).reverse
  let scheduled := ScheduledChronologicalPrivateCm.bank (TenScreenScheduledSlotCm.bank live scratch) ledger
  have ready := scheduler.subrun (install N live rfl)
    (m := initialBank ctx I caps h b counts rs) (s := scheduled)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) x <;> first | rfl | cases x)
  have wrote := collector.drawRun reached (m := scheduled) (s := returned target)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro ((_ | _) | _) x <;> first | rfl | cases x)
  simpa only [block, List.nil_append] using ready.draw.seq wrote

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    {response : Option (State r.endpoint.a)}
    (report : scan rh grh N (List.ofFn (TenScreenNumericCm.window N)) (initial r.endpoint.a positive) middle =
      some (response, tail))
    (width : ℕ) (columnFit : ∀ s, response = some s →
      ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width)
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (initialBank ctx I caps h b counts rs) (responseBank N rs r response) used work := by
  obtain ⟨used,_,split,reached⟩ := Chronological.accepted rh grh odd installed ctx key I J caps h b counts eligible
    r endpoint positive fits (TenScreenNumericCm.window N) margin sample report width columnFit rs
  exact ⟨used,_,split,from_schedule ctx I caps h b counts rs reached⟩

theorem factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d)
    {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, tail))
    (rs : List TenScreenPrivateParityCm.Row) :
    let found := discovered (ScheduledPrivateTraceCm.rawTree I ctx caps h b counts) d
    ∃ used work, coins = used ++ tail ∧
      block.Exec (initialBank ctx I caps h b counts rs) (ScheduledPrivateFactorCm.foundStation N found rs) used work := by
  intro found
  obtain ⟨used,_,split,reached⟩ := Chronological.factor rh grh odd installed ctx key I J caps h b counts eligible
    d got (TenScreenNumericCm.window N) margin sample rs
  have mounted := from_schedule ctx I caps h b counts rs reached
  exact ⟨used,_,split,mounted⟩

end ScheduledFullPrivateSlotCm

#print axioms ScheduledFullPrivateSlotCm.scalar
#print axioms ScheduledFullPrivateSlotCm.factors
#print axioms ScheduledFullPrivateSlotCm.accepted
#print axioms ScheduledFullPrivateSlotCm.factor
