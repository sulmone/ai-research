/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidTraceCm
public import Batteries.Tactic.OpenPrivate
public import ScheduledPrivateTraceCm
import all ScheduledPrivateTraceCm
public import NumericFullPrivateTraceCm
import all NumericFullPrivateTraceCm
public import ScheduledPrivateFactorCm
import all ScheduledPrivateFactorCm
public import TenScreenLiveSlotCm
import all TenScreenLiveSlotCm
public import NumericFullPrivateSlotCm
import all NumericFullPrivateSlotCm
public import ChronologicalPrivateSlotCm
import all ChronologicalPrivateSlotCm

public section

/-! Price the early factor slot on the same numerical collector, then
charge the clearing of the actual pending frames. -/
noncomputable section
namespace NumericPrivatePaidFactorCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps Counts)
open CofinalPrivateHistoryPlanCm (History)
open ScheduledPrivateTraceCm (Visit jobs rawTree rawFrame bank station)
open NumericFullPrivateTraceCm (Trace lap)
open BitTape.Private.Capture.Slot (model discovered bootBand)
open ScheduledChronologicalPrivateCm (initialBank)
open ConfigurablePrivateScreensCm (Window)
open private bootFee reloadAt runLink source from ScheduledPrivateTraceCm
open private NumericFullPrivateTraceCm.step from NumericFullPrivateTraceCm
open private finish_factor from ScheduledPrivateFactorCm

set_option maxRecDepth 33000
set_option maxHeartbeats 6300000

variable {N raw : ℕ} {I : Reduced N}

namespace Live
open TenScreenLiveSlotCm (Tape bank boot)
open ConfigurablePrivateScreensCm (Window windowsTree)
open private pairLink flagCode flag_run retain slotFlag from TenScreenLiveSlotCm
open private NumericFullPrivateSlotCm.Live.screened from NumericFullPrivateSlotCm

def price (raw : ℕ) (ctx : T) (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (d : ℕ) : ℕ :=
  let found := discovered (model N ctx (.ofAccepted I) caps (h+1) b counts) d
  (NumericPrivatePaidSlotCm.classPrice raw ctx I J caps h b counts + 1 +
    TreeIO.bill flagCode found found false 20) + 1 + (1 + 2)

theorem factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num raw)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d)
    (windows : Fin 10 → Window) {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (some J, tail)) :
    let found := discovered (model N ctx (.ofAccepted I) caps (h+1) b counts) d
    ∃ used, coins = used ++ tail ∧ NumericFullPrivateSlotCm.Live.block.Exec (boot ctx I caps h b counts windows)
      (bank (TreeIO.state found false) (TreeIO.tape (windowsTree (List.ofFn windows))) []) used
      (price raw ctx I J caps h b counts d) := by
  intro found
  let schedule := TreeIO.tape (windowsTree (List.ofFn windows))
  let stop := bank (TreeIO.state found false) schedule []
  obtain ⟨used, split, sampled⟩ := NumericPrivatePaidSlotCm.class_pays rh grh odd installed ctx key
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
  have keep : Sweep.retain (fun _ : Tape => true) stop = stop := by
    funext i
    simp [Sweep.retain]
  rw [keep] at stay
  have stopNow := Draw.Block.choose_no (P := NumericFullPrivateSlotCm.Live.screened) (cond := slotFlag) rfl stay
  have all := (picked.seq clear.draw).seq stopNow
  rw [List.append_nil,List.append_nil] at all
  exact ⟨used,split,by
    have tag : (if (false : Bool) = true then (3 : ℕ) else 2) = 2 := rfl
    simpa only [NumericFullPrivateSlotCm.Live.block,retain,price,found,schedule,discovered,tag,ite_false,
      Bool.false_eq_true,Nat.zero_add,stop] using all⟩

end Live

namespace Chronological
open ChronologicalPrivateSlotCm (Tape bank output privateStream)
open private slotLink from ChronologicalPrivateSlotCm
open private NumericFullPrivateSlotCm.Chronological.preserveTape from NumericFullPrivateSlotCm

theorem factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num raw)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d)
    (windows : Fin 10 → Window) {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (some J, tail))
    (rs : List TenScreenPrivateParityCm.Row) :
    let found := discovered (model N ctx (.ofAccepted I) caps (h+1) b counts) d
    ∃ used, coins = used ++ tail ∧
      NumericFullPrivateSlotCm.Chronological.block.Exec (bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
        (output windows found false rs) used (Live.price raw ctx I J caps h b counts d + 1 + 3) := by
  intro found
  obtain ⟨used,split,reached⟩ := Live.factor rh grh odd installed ctx key I J caps h b counts eligible
    d got windows margin sample
  have mounted := slotLink.drawRun reached
    (m := bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows) (privateStream rs).reverse)
    (s := output windows found false rs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) e <;> first | rfl | cases e)
  exact ⟨used,split,by
    simpa only [NumericFullPrivateSlotCm.Chronological.block,List.append_nil] using mounted.seq (NumericFullPrivateSlotCm.Chronological.preserveTape windows found rs)⟩

end Chronological

open private from_schedule from NumericFullPrivateSlotCm

def slotPrice (raw : ℕ) (ctx : T) (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (d : ℕ) : ℕ :=
  TenScreenNumericCm.price N + 1 + (Live.price raw ctx I J caps h b counts d + 1 + 3)

theorem slot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num raw)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d)
    {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (some J, tail))
    (rs : List TenScreenPrivateParityCm.Row) :
    let found := discovered (ScheduledPrivateTraceCm.rawTree I ctx caps h b counts) d
    ∃ used, coins = used ++ tail ∧
      NumericFullPrivateSlotCm.block.Exec (initialBank ctx I caps h b counts rs) (ScheduledPrivateFactorCm.foundStation N found rs) used (slotPrice raw ctx I J caps h b counts d) := by
  intro found
  obtain ⟨used,split,reached⟩ := Chronological.factor rh grh odd installed ctx key I J caps h b counts eligible
    d got (TenScreenNumericCm.window N) margin sample rs
  have mounted := from_schedule ctx I caps h b counts rs reached
  exact ⟨used,split,mounted⟩

def factorWork (raw : ℕ) (ctx : T) (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (now : Bool) (d pending : ℕ) : ℕ :=
  (bootFee N now (rawTree I ctx caps h b counts) + 1 + slotPrice raw ctx I J caps h b counts d +
    1 + (pending + 4)) + 2

theorem reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : bootBand ctx = num raw)
    {caps : Caps} {vs : List (Visit I)} {before middle after : List Bool}
    (trace : Trace rh grh raw I caps vs before middle) (history : History)
    (J : Reduced N) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d) (rest : List Cell)
    (margin : BitXUncut.margin N ≤ after.length)
    (draw : NumericPrivateDrawCm.cursor rh grh raw N middle = (some J, after)) :
    let tree := rawTree I ctx caps h b counts
    let final := history.after vs
    ∃ (used : List Bool) (bill : List (Visit I × ℕ)), before = used ++ after ∧ bill.map Prod.fst = vs ∧
      (∀ e ∈ bill, NumericPrivatePaidTraceCm.ScreenPaid rh grh e.1 e.2) ∧
      NumericFullPrivateTraceCm.block.Exec
        (bank (station N history.last history.rows) (jobs ctx caps vs ++ (rawFrame tree ++ rest)) (TreeIO.tape (num N)))
        (bank (ScheduledPrivateFactorCm.foundStation N (discovered tree d) final.rows) [] (TreeIO.tape (num N)))
        used (NumericPrivatePaidTraceCm.amount raw ctx caps bill +
          factorWork raw ctx I J caps h b counts final.last d rest.length + 1) := by
  intro tree final
  obtain ⟨used,bill,split,order,paid,earlier⟩ := NumericPrivatePaidTraceCm.travel rh grh odd installed ctx key
    trace history (rawFrame tree ++ rest)
  have loaded := reloadAt I ctx caps h b counts final.last final.rows rest
  obtain ⟨sampled,suffix,found⟩ := slot rh grh odd installed ctx key
    I J caps h b counts eligible d got margin draw final.rows
  have mounted := runLink.drawRun found
    (m := bank (initialBank ctx I caps h b counts final.rows) rest (TreeIO.tape (num N)))
    (s := bank (ScheduledPrivateFactorCm.foundStation N (discovered tree d) final.rows) rest (TreeIO.tape (num N)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|b) x; cases x; cases b <;> rfl)
  have clear := finish_factor I ctx caps h b counts d final.rows rest
  have lastLap : lap.Exec
      (bank (station N final.last final.rows) (rawFrame tree ++ rest) (TreeIO.tape (num N)))
      (bank (ScheduledPrivateFactorCm.foundStation N (discovered tree d) final.rows) [] (TreeIO.tape (num N)))
      sampled (bootFee N final.last tree + 1 + slotPrice raw ctx I J caps h b counts d + 1 + (rest.length + 4)) := by
    simpa only [lap,NumericFullPrivateTraceCm.step,List.nil_append,List.append_nil] using (loaded.draw.seq mounted).seq clear
  have pendingFrame : bank (station N final.last final.rows) (rawFrame tree ++ rest) (TreeIO.tape (num N)) source ≠ [] := by
    change rawFrame tree ++ rest ≠ []
    simp [rawFrame,List.append_assoc]
  have all := earlier.trans (lastLap.travel pendingFrame)
  exact ⟨used ++ sampled,bill,by rw [split,suffix,List.append_assoc],order,paid,by
    simpa only [NumericFullPrivateTraceCm.block,factorWork,tree,source] using all.exit rfl⟩

end NumericPrivatePaidFactorCm

#print axioms NumericPrivatePaidFactorCm.slot
#print axioms NumericPrivatePaidFactorCm.reached
