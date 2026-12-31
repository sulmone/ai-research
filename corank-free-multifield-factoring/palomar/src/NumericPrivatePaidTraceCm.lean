/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidSlotCm
import all NumericPrivatePaidSlotCm
public import CofinalPrivateHistoryTraceCm
public import Batteries.Tactic.OpenPrivate
public import ScheduledPrivateTraceCm
import all ScheduledPrivateTraceCm
public import NumericFullPrivateTraceCm
import all NumericFullPrivateTraceCm
public import ScheduledPrivateFactorCm
import all ScheduledPrivateFactorCm

public section

/-! Sum the exact charged screen and local work of each reached visit on
the same chronological collector, preserving the completed history. -/
noncomputable section
namespace NumericPrivatePaidTraceCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps)
open MainPrivateScreenReports (initial)
open CofinalPrivateHistoryPlanCm (History)
open ScheduledPrivateTraceCm (Tape Visit jobs rawFrame bank station)
open NumericFullPrivateTraceCm (Trace kept lap)
open ConfigurablePrivateScreensCm (Charged)
open private bootFee reloadAt runLink source from ScheduledPrivateTraceCm
open private NumericFullPrivateTraceCm.step responseEq from NumericFullPrivateTraceCm
open private finish finish_normal from ScheduledPrivateFactorCm

set_option maxRecDepth 33000
set_option maxHeartbeats 6300000

variable {N raw : ℕ} {I : Reduced N}

def slotPrice (raw : ℕ) (ctx : T) (caps : Caps) (v : Visit I) (screenWork : ℕ) : ℕ :=
  NumericPrivatePaidSlotCm.price raw ctx I v.draw caps v.remaining v.launched v.counts
    v.row v.positive v.response v.parityWidth screenWork

def localPrice (raw : ℕ) (ctx : T) (caps : Caps) (v : Visit I) : ℕ :=
  bootFee N false (v.boot ctx caps) + 1 + slotPrice raw ctx caps v 0 + 1 + 3 + 2

def amount (raw : ℕ) (ctx : T) (caps : Caps) (bill : List (Visit I × ℕ)) : ℕ :=
  (bill.map (fun entry => localPrice raw ctx caps entry.1 + entry.2)).sum

@[expose] def ScreenPaid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (v : Visit I) (work : ℕ) : Prop :=
  ∃ coins tail, Charged rh grh N (List.ofFn (TenScreenNumericCm.window N))
    (initial v.row.endpoint.a v.positive) coins v.response tail work

theorem amount_split (raw : ℕ) (ctx : T) (caps : Caps) (bill : List (Visit I × ℕ)) :
    amount raw ctx caps bill = (bill.map (fun entry => localPrice raw ctx caps entry.1)).sum +
      (bill.map Prod.snd).sum := by
  induction bill with
  | nil => rfl
  | cons entry next ih =>
    simp only [amount,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem boot_same (now : Bool) (x : T) : bootFee N now x = bootFee N false x := by
  cases now <;> rfl

private theorem visit_exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num raw)
    {caps : Caps} (v : Visit I) (eligible : v.counts.rows < caps.rows)
    {before middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N before = (some v.draw, middle))
    {screenWork : ℕ}
    (charge : Charged rh grh N (List.ofFn (TenScreenNumericCm.window N))
      (initial v.row.endpoint.a v.positive) middle v.response tail screenWork)
    (history : History) (rest : List Cell) :
    let next := history.record v.row v.response
    ∃ used, before = used ++ tail ∧ lap.Exec
      (bank (station N history.last history.rows) (v.frame ctx caps ++ rest) (TreeIO.tape (num N)))
      (bank (station N next.last next.rows) rest (TreeIO.tape (num N))) used
      (bootFee N history.last (v.boot ctx caps) + 1 + slotPrice raw ctx caps v screenWork + 1 + 3) := by
  intro next
  have loaded := reloadAt I ctx caps v.remaining v.launched v.counts history.last history.rows rest
  obtain ⟨used,split,reached⟩ := NumericPrivatePaidSlotCm.accepted rh grh odd installed ctx key
    I v.draw caps v.remaining v.launched v.counts eligible v.row v.endpoint v.positive v.fits
    margin sample charge v.parityWidth v.columnsFit history.rows
  rw [responseEq] at reached
  have ran := runLink.drawRun reached
    (m := bank (ScheduledChronologicalPrivateCm.initialBank ctx I caps v.remaining v.launched v.counts history.rows)
      rest (TreeIO.tape (num N)))
    (s := bank (station N next.last next.rows) rest (TreeIO.tape (num N)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|b) h; cases h; cases b <;> rfl)
  have closed := finish_normal N next.last next.rows rest (TreeIO.tape (num N))
  refine ⟨used,split,?_⟩
  simpa only [lap,NumericFullPrivateTraceCm.step,Visit.frame,Visit.boot,slotPrice,List.nil_append,List.append_nil] using
    (loaded.draw.seq ran).seq closed

theorem travel (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num raw)
    {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh raw I caps vs before after) (history : History) (rest : List Cell) :
    let final := history.after vs
    ∃ (used : List Bool) (bill : List (Visit I × ℕ)), before = used ++ after ∧
      bill.map Prod.fst = vs ∧ (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) ∧
      lap.Travel (.inr false) (bank (station N history.last history.rows) (jobs ctx caps vs ++ rest)
        (TreeIO.tape (num N)))
        (bank (station N final.last final.rows) rest (TreeIO.tape (num N))) used (amount raw ctx caps bill) := by
  induction trace generalizing history with
  | done bits =>
    exact ⟨[],[],rfl,rfl,by simp,.refl _ _⟩
  | @step v visits before middle tail after eligible margin sample report continued ih =>
    obtain ⟨screenWork,charge⟩ := ConfigurablePrivateScreensCm.charge report
    obtain ⟨used,split,visit⟩ := visit_exec rh grh odd installed ctx key v eligible margin sample charge
      history (jobs ctx caps visits ++ rest)
    obtain ⟨more,bill,suffix,order,paid,next⟩ := ih (history.record v.row v.response)
    have pending : bank (station N history.last history.rows)
        (v.frame ctx caps ++ (jobs ctx caps visits ++ rest)) (TreeIO.tape (num N)) source ≠ [] := by
      change (v.frame ctx caps ++ (jobs ctx caps visits ++ rest)) ≠ []
      simp [Visit.frame,rawFrame,List.append_assoc]
    have ran := (visit.travel pending).trans next
    have current : ScreenPaid rh grh v screenWork := ⟨middle,tail,charge⟩
    have cost : (bootFee N history.last (v.boot ctx caps) + 1 + slotPrice raw ctx caps v screenWork + 1 + 3)
        + 2 + amount raw ctx caps bill = amount raw ctx caps ((v,screenWork) :: bill) := by
      rw [boot_same]
      have splitPrice : slotPrice raw ctx caps v screenWork = slotPrice raw ctx caps v 0 + screenWork :=
        NumericPrivatePaidSlotCm.price_split raw ctx I v.draw caps v.remaining v.launched v.counts
          v.row v.positive v.response v.parityWidth screenWork
      rw [splitPrice]
      simp only [amount,List.map_cons,List.sum_cons,localPrice]
      omega
    refine ⟨used ++ more,(v,screenWork)::bill,by rw [split,suffix,List.append_assoc],
      by simp only [List.map_cons,order],?_,?_⟩
    · intro entry member
      rcases List.mem_cons.mp member with rfl | former
      · exact current
      · exact paid entry former
    · rw [cost] at ran
      change lap.Travel source
        (bank (station N history.last history.rows) ((v.frame ctx caps ++ jobs ctx caps visits) ++ rest)
          (TreeIO.tape (num N))) _ _ _
      rwa [List.append_assoc]

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num raw)
    {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh raw I caps vs before after) (history : History) :
    let final := history.after vs
    ∃ (used : List Bool) (bill : List (Visit I × ℕ)), before = used ++ after ∧
      bill.map Prod.fst = vs ∧ (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) ∧
      NumericFullPrivateTraceCm.block.Exec
        (bank (station N history.last history.rows) (jobs ctx caps vs) (TreeIO.tape (num N)))
        (bank (station N final.last final.rows) [] (TreeIO.tape (num N))) used (amount raw ctx caps bill + 1) := by
  intro final
  obtain ⟨used,bill,split,order,paid,ran⟩ := travel rh grh odd installed ctx key trace history []
  rw [List.append_nil] at ran
  exact ⟨used,bill,split,order,paid,ran.exit rfl⟩

end NumericPrivatePaidTraceCm

#print axioms NumericPrivatePaidTraceCm.amount_split
#print axioms NumericPrivatePaidTraceCm.travel
#print axioms NumericPrivatePaidTraceCm.accepted
