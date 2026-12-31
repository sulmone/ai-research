/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericFullPrivateSlotCm
public import Batteries.Tactic.OpenPrivate
import all NumericFullPrivateSlotCm
public import TenScreenPrivateSlotCm
import all TenScreenPrivateSlotCm
public import FullPrivateParityCm
import all FullPrivateParityCm
public import TenScreenLiveSlotCm
import all TenScreenLiveSlotCm
public import TenScreenLiveParityCm
import all TenScreenLiveParityCm
public import ChronologicalPrivateSlotCm
import all ChronologicalPrivateSlotCm

public section

/-! Expose the cost of the actual numeric class draw, mounted ten screens,
parity writer, and chronology append for a reached private visit. -/
noncomputable section
namespace NumericPrivatePaidSlotCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (Window windowsTree scan Charged answer)
open BitTape.Private.Capture.Slot (model picked accept bootBand classPrepare classCommit class_prepare class_commit)
open ScheduledFullPrivateSlotCm (row)
open private prepare commit from TenScreenPrivateSlotCm
open private pack from FullPrivateParityCm

set_option maxRecDepth 30000
set_option maxHeartbeats 5700000

variable {N raw : ℕ}

def classPrice (raw : ℕ) (ctx : T) (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) : ℕ :=
  let old := model N ctx (.ofAccepted I) caps (h+1) b counts
  Suspend.roundFee classPrepare classCommit old (.pair (num raw) (num N))
    (BitTape.Private.Class.returned (some J)) (picked old (BitTape.Private.Endpoint.result I J))
    true true (38*caps.rows.size+100) (BitYSlotControl.operationFee N+200) (NumericPrivateClassCallCm.price raw N)

theorem class_pays (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : bootBand ctx = num raw)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (hit : NumericPrivateDrawCm.cursor rh grh raw N coins = (some J, tail)) :
    let old := model N ctx (.ofAccepted I) caps (h+1) b counts
    ∃ used, coins = used ++ tail ∧ NumericPrivateSlotCm.block.Exec (TreeIO.state old true)
      (TreeIO.state (picked old (BitTape.Private.Endpoint.result I J)) true) used
      (classPrice raw ctx I J caps h b counts) := by
  intro old
  have get := class_prepare raw N ctx (.ofAccepted I) caps (h+1) b counts key
  rw [BitTape.Private.Capture.Slot.openSlots,ite_eq_right (Nat.not_le.mpr eligible),
    ite_eq_right (Nat.succ_ne_zero h)] at get
  have set := class_commit installed ctx I J caps (h+1) b counts
  obtain ⟨used,split,ran⟩ := NumericPrivateClassCallCm.run rh grh odd margin hit
  exact ⟨used,split,by simpa only [NumericPrivateSlotCm.block,classPrice,old] using Suspend.go get ran set⟩

theorem screen_pays (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ctx : T) (I : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (r : PrivateChronological.Row N) (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N)
    (windows : Fin 10 → Window) {coins tail : List Bool} {response : Option (State r.endpoint.a)}
    {work : ℕ} (paid : Charged rh grh N (List.ofFn windows) (initial r.endpoint.a positive) coins response tail work) :
    ∃ used, coins = used ++ tail ∧ TenScreenPrivateSlotCm.block.Exec
      (TreeIO.state (TenScreenPrivateSlotCm.input ctx (.ofAccepted I) caps (h+1) b counts r (List.ofFn windows)) true)
      (TreeIO.state (TenScreenPrivateSlotCm.output r response) false) used
      (TenScreenPrivateSlotCm.price ctx (.ofAccepted I) caps (h+1) b counts r positive
        (List.ofFn windows) response (work+1)) := by
  obtain ⟨used,split,ran⟩ := paid.exec fits
  exact ⟨used,split,Suspend.go
    (prepare ctx (.ofAccepted I) caps (h+1) b counts r positive (List.ofFn windows)) ran
    (commit ctx (.ofAccepted I) caps (h+1) b counts r (List.ofFn windows) response)⟩

def parityPrice (r : TenScreenPrivateParityCm.Row) (width : ℕ) : ℕ :=
  let full := FullPrivateParityCm.augmented r
  TreeIO.bill pack (TenScreenPrivateParityCm.input r) (TenScreenPrivateParityCm.input full) true 18 + 1 +
    TreeIO.bill TenScreenPrivateParityCm.program (TenScreenPrivateParityCm.input full)
      (TenScreenPrivateParityCm.result full) true (TenScreenPrivateParityCm.width full width)

theorem parity_pays (r : TenScreenPrivateParityCm.Row) (width : ℕ)
    (fits : ∀ e ∈ TenScreenPrivateParityCm.entries r.factors, e.1.code.size ≤ width) :
    FullPrivateParityCm.block.Exec (TreeIO.state (TenScreenPrivateParityCm.input r) true)
      (TreeIO.state (TenScreenPrivateParityCm.result (FullPrivateParityCm.augmented r)) true)
      (parityPrice r width) := by
  have call : Call pack (TenScreenPrivateParityCm.input r)
      (.pair (TenScreenPrivateParityCm.input (FullPrivateParityCm.augmented r)) (.bit true)) 18 := by
    apply Call.body
    exact (((Within.arg.left.mk Within.arg.right).mk Within.arg.right).mk Within.literal).mono (by decide)
  simpa only [FullPrivateParityCm.block,parityPrice] using
    (TreeIO.one call).seq (TenScreenPrivateParityCm.run (FullPrivateParityCm.augmented r) width fits)

namespace Live

open TenScreenLiveSlotCm (Tape bank boot)
open private pairLink flagCode flag_run attach attachPrice attach_run retain slotFlag from TenScreenLiveSlotCm
open private active present from TenScreenLiveParityCm
open private NumericFullPrivateSlotCm.Live.writer NumericFullPrivateSlotCm.Live.fromScreen
  NumericFullPrivateSlotCm.Live.screened NumericFullPrivateSlotCm.Live.skipped from NumericFullPrivateSlotCm

def writePrice (r : PrivateChronological.Row N) (response : Option (State r.endpoint.a)) (width : ℕ) : ℕ :=
  response.elim 3 (fun s => parityPrice (TenScreenLiveParityCm.row r s) width + 4)

private theorem written (r : PrivateChronological.Row N) (s : State r.endpoint.a) (schedule : T) (width : ℕ)
    (fits : ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width) :
    NumericFullPrivateSlotCm.Live.fromScreen.Exec
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r (some s)) false) (TreeIO.tape schedule) [])
      (bank (TreeIO.state (TenScreenPrivateParityCm.result (row r s)) true) (TreeIO.tape schedule) [])
      [] (writePrice r (some s) width) := by
  let original := TenScreenLiveParityCm.row r s
  let start := bank (TreeIO.state (TenScreenPrivateParityCm.input original) false) (TreeIO.tape schedule) []
  let activeState := bank (TreeIO.state (TenScreenPrivateParityCm.input original) true) (TreeIO.tape schedule) []
  let done := bank (TreeIO.state (TenScreenPrivateParityCm.result (row r s)) true) (TreeIO.tape schedule) []
  have enable := Order.Control.exec active start activeState (by
    rintro (i|b)
    · cases i <;> rfl
    · cases b <;> rfl)
  have executed := parity_pays original width fits
  have emitted := pairLink.subrun executed (m := activeState) (s := done)
    (fun _ => rfl) (fun _ => rfl) (by rintro (i|b) z; cases z; cases b <;> rfl)
  have seen : present (peek start) = true := rfl
  have ran := Draw.Block.choose_yes (D := retain) (cond := present) seen (enable.seq emitted).draw
  have cost : 1+1+parityPrice original width+2 = writePrice r (some s) width := by
    simp only [writePrice,Option.elim_some,original]
    omega
  have starts : start =
      bank (TreeIO.state (TenScreenPrivateSlotCm.output r (some s)) false) (TreeIO.tape schedule) [] := rfl
  have ends : done =
      bank (TreeIO.state (TenScreenPrivateParityCm.result (row r s)) true) (TreeIO.tape schedule) [] := rfl
  rw [starts,ends,cost] at ran
  simpa only [NumericFullPrivateSlotCm.Live.fromScreen,NumericFullPrivateSlotCm.Live.writer] using ran

def price (raw : ℕ) (ctx : T) (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (r : PrivateChronological.Row N) (positive : 0 < r.endpoint.a) (windows : Fin 10 → Window)
    (response : Option (State r.endpoint.a)) (width work : ℕ) : ℕ :=
  let old := model N ctx (.ofAccepted I) caps (h+1) b counts
  let success := accept old r
  let schedule := windowsTree (List.ofFn windows)
  (classPrice raw ctx I J caps h b counts + 1 + TreeIO.bill flagCode success success true 20) + 1 +
    (((attachPrice success schedule + 1 +
      TenScreenPrivateSlotCm.price ctx (.ofAccepted I) caps (h+1) b counts r positive
        (List.ofFn windows) response (work+1)) + 1 + writePrice r response width) + 2)

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : bootBand ctx = num raw)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (result : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (some J, middle))
    {response : Option (State r.endpoint.a)}
    {work : ℕ} (paid : Charged rh grh N (List.ofFn windows) (initial r.endpoint.a positive) middle response tail work)
    (width : ℕ) (columnFit : ∀ s, response = some s →
      ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width) :
    let data := response.elim T.nil (fun s => TenScreenPrivateParityCm.result (row r s))
    ∃ used, coins = used ++ tail ∧
      NumericFullPrivateSlotCm.Live.block.Exec (boot ctx I caps h b counts windows)
        (bank (TreeIO.state data response.isSome) (TreeIO.tape (windowsTree (List.ofFn windows))) []) used
        (price raw ctx I J caps h b counts r positive windows response width work) := by
  intro data
  let schedule := windowsTree (List.ofFn windows)
  let old := model N ctx (.ofAccepted I) caps (h+1) b counts
  let success := accept old r
  obtain ⟨first, used, sampled⟩ := class_pays rh grh odd installed ctx key
    I J caps h b counts eligible margin sample
  rw [result] at sampled
  obtain ⟨second, remaining, scanned⟩ := screen_pays rh grh ctx I caps h b counts r positive fits windows paid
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
  have filled : NumericFullPrivateSlotCm.Live.fromScreen.Exec
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r response) false) (TreeIO.tape schedule) [])
      (bank (TreeIO.state data response.isSome) (TreeIO.tape schedule) []) [] (writePrice r response width) := by
    cases response with
    | none => exact NumericFullPrivateSlotCm.Live.skipped schedule
    | some s => exact written r s schedule width (columnFit s rfl)
  have mounted := ((attach_run success schedule).draw.seq screening).seq filled
  rw [List.nil_append, List.append_nil] at mounted
  have go := Draw.Block.choose_yes (D := retain) (cond := slotFlag) rfl mounted
  have all := (picked.seq flag.draw).seq go
  rw [List.append_nil] at all
  exact ⟨first++second, by rw [used, remaining, List.append_assoc], by
    have tag : (if (true : Bool) = true then (3 : ℕ) else 2) = 3 := rfl
    simpa only [NumericFullPrivateSlotCm.Live.block,NumericFullPrivateSlotCm.Live.screened,price,old,
      success,schedule,accept,tag,ite_true] using all⟩

end Live

namespace Chronological

open ChronologicalPrivateSlotCm (Tape bank output privateStream committed)
open NumericFullPrivateSlotCm.Chronological (returnBank)
open private slotLink write from ChronologicalPrivateSlotCm
open private NumericFullPrivateSlotCm.Chronological.appendIfKept
  NumericFullPrivateSlotCm.Chronological.preserveTape from NumericFullPrivateSlotCm

@[expose] def appendPrice (r : PrivateChronological.Row N) (response : Option (State r.endpoint.a)) : ℕ :=
  response.elim 3 (fun s => TreeIO.width (TenScreenPrivateParityCm.result (row r s)) + 7 + 2)

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : bootBand ctx = num raw)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (some J, middle))
    {response : Option (State r.endpoint.a)}
    {work : ℕ} (paid : Charged rh grh N (List.ofFn windows) (initial r.endpoint.a positive) middle response tail work)
    (width : ℕ) (columnFit : ∀ s, response = some s →
      ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width)
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used, coins = used ++ tail ∧ NumericFullPrivateSlotCm.Chronological.block.Exec
      (bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
      (returnBank windows rs r response) used
      (Live.price raw ctx I J caps h b counts r positive windows response width work + 1 + appendPrice r response) := by
  obtain ⟨used,split,reached⟩ := Live.accepted rh grh odd installed ctx key
    I J caps h b counts eligible r endpoint positive fits windows margin sample paid width columnFit
  let data := response.elim T.nil (fun s => TenScreenPrivateParityCm.result (row r s))
  let start := bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse
  let step := output windows data response.isSome rs
  have mounted := slotLink.drawRun reached (m := start) (s := step)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) e <;> first | rfl | cases e)
  have keep : NumericFullPrivateSlotCm.Chronological.appendIfKept.Exec step (returnBank windows rs r response) [] (appendPrice r response) := by
    cases response with
    | none => exact NumericFullPrivateSlotCm.Chronological.preserveTape windows .nil rs
    | some s => exact write windows rs (row r s)
  exact ⟨used,split,by simpa only [NumericFullPrivateSlotCm.Chronological.block,List.append_nil] using mounted.seq keep⟩

end Chronological

open ScheduledChronologicalPrivateCm (initialBank)
open private from_schedule from NumericFullPrivateSlotCm

def price (raw : ℕ) (ctx : T) (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (r : PrivateChronological.Row N) (positive : 0 < r.endpoint.a)
    (response : Option (State r.endpoint.a)) (width work : ℕ) : ℕ :=
  TenScreenNumericCm.price N + 1 +
    (Live.price raw ctx I J caps h b counts r positive (TenScreenNumericCm.window N) response width work
      + 1 + Chronological.appendPrice r response)

theorem price_split (raw : ℕ) (ctx : T) (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (r : PrivateChronological.Row N) (positive : 0 < r.endpoint.a)
    (response : Option (State r.endpoint.a)) (width work : ℕ) :
    price raw ctx I J caps h b counts r positive response width work =
      price raw ctx I J caps h b counts r positive response width 0 + work := by
  dsimp only [price,Live.price,TenScreenPrivateSlotCm.price,Suspend.roundFee]
  omega

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : bootBand ctx = num raw)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (some J, middle))
    {response : Option (State r.endpoint.a)}
    {work : ℕ} (paid : Charged rh grh N (List.ofFn (TenScreenNumericCm.window N))
      (initial r.endpoint.a positive) middle response tail work)
    (width : ℕ) (columnFit : ∀ s, response = some s →
      ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ width)
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used, coins = used ++ tail ∧ NumericFullPrivateSlotCm.block.Exec
      (initialBank ctx I caps h b counts rs) (NumericFullPrivateSlotCm.responseBank N rs r response)
      used (price raw ctx I J caps h b counts r positive response width work) := by
  obtain ⟨used,split,reached⟩ := Chronological.accepted rh grh odd installed ctx key
    I J caps h b counts eligible r endpoint positive fits (TenScreenNumericCm.window N) margin sample
    paid width columnFit rs
  have charged := from_schedule ctx I caps h b counts rs reached
  exact ⟨used,split,by simpa only [price,NumericFullPrivateSlotCm.responseBank] using charged⟩

end NumericPrivatePaidSlotCm

#print axioms NumericPrivatePaidSlotCm.class_pays
#print axioms NumericPrivatePaidSlotCm.accepted
#print axioms NumericPrivatePaidSlotCm.price_split
