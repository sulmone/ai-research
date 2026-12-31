module

public import ScheduledPrivateTraceCm
public import Batteries.Tactic.OpenPrivate
import all ScheduledPrivateTraceCm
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

public section

/-! Stop the same raw-slot loop when its class reducer returns a
divisor. The divisor tree and previously retained rows stay resident. -/
noncomputable section
namespace ScheduledPrivateFactorCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (Window windowsTree)
open BitTape.Private.Capture.Slot (model discovered)
open ScheduledPrivateTraceCm (Tape Visit Trace kept jobs bank station rawTree rawFrame step)
open private reloadAt runLink localTapes source slot from ScheduledPrivateTraceCm
open private pairLink flag_run retain slotFlag from TenScreenLiveSlotCm
open private screened from TenScreenLiveParityCm
open private slotLink retained appended halt from ChronologicalPrivateSlotCm
open private scheduler collector from ScheduledChronologicalPrivateCm
open private scratch install from TenScreenScheduledSlotCm

set_option maxRecDepth 29000
set_option maxHeartbeats 700000

variable {N k : ℕ}

private theorem factor_live (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (factor : BitTape.Private.Endpoint.result I J = .factor d)
    (windows : Fin 10 → Window) {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, tail)) :
    let found := discovered (model N ctx (.ofAccepted I) caps (h+1) b counts) d
    ∃ used work, coins = used ++ tail ∧
      TenScreenLiveParityCm.block.Exec (TenScreenLiveSlotCm.boot ctx I caps h b counts windows)
        (TenScreenLiveSlotCm.bank (TreeIO.state found false)
          (TreeIO.tape (windowsTree (List.ofFn windows))) []) used work := by
  intro found
  let schedule := TreeIO.tape (windowsTree (List.ofFn windows))
  let final := TenScreenLiveSlotCm.bank (TreeIO.state found false) schedule []
  obtain ⟨used, split, sampled⟩ := BitTape.Private.Capture.Slot.class_exec rh grh odd installed ctx key
    I J caps h b counts eligible margin sample
  rw [factor] at sampled
  have picked := pairLink.drawRun sampled (m := TenScreenLiveSlotCm.boot ctx I caps h b counts windows)
    (s := TenScreenLiveSlotCm.bank (TreeIO.state found true) schedule [])
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have flagged := pairLink.subrun
    (TreeIO.one (flag_run (model N ctx (.ofAccepted I) caps (h+1) b counts) (num d) false))
    (m := TenScreenLiveSlotCm.bank (TreeIO.state found true) schedule []) (s := final)
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have stand := (Sweep.exec (fun _ : TenScreenLiveSlotCm.Tape => true) final 0 (by simp)).draw
  have choice := Draw.Block.choose_no (P := screened) (cond := slotFlag) rfl stand
  have replay := (picked.seq flagged.draw).seq choice
  rw [List.append_nil, List.append_nil] at replay
  exact ⟨used, _, split, replay⟩

def foundStation (N : ℕ) (found : T) (rows : List TenScreenPrivateParityCm.Row) :=
  localTapes (TreeIO.tape found) [] (TreeIO.tape (TenScreenNumericCm.schedule N)) rows

private theorem factor_slot (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (factor : BitTape.Private.Endpoint.result I J = .factor d)
    {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, tail))
    (rows : List TenScreenPrivateParityCm.Row) :
    ∃ used work, coins = used ++ tail ∧ ScheduledChronologicalPrivateCm.block.Exec
      (ScheduledChronologicalPrivateCm.initialBank ctx I caps h b counts rows)
      (foundStation N (discovered (rawTree I ctx caps h b counts) d) rows) used work := by
  let windows := TenScreenNumericCm.window N
  let live := TenScreenLiveSlotCm.boot ctx I caps h b counts windows
  let ledger := (ChronologicalPrivateSlotCm.privateStream rows).reverse
  let scheduled := ScheduledChronologicalPrivateCm.bank (TenScreenScheduledSlotCm.bank live scratch) ledger
  let result := discovered (rawTree I ctx caps h b counts) d
  let found := ChronologicalPrivateSlotCm.output windows result false rows
  have ready := scheduler.subrun (install N live rfl)
    (m := ScheduledChronologicalPrivateCm.initialBank ctx I caps h b counts rows) (s := scheduled)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) x <;> first | rfl | cases x)
  obtain ⟨used,_,split,resolved⟩ := factor_live rh grh odd installed ctx key I J caps h b counts eligible
    d factor windows margin sample
  have reached := slotLink.drawRun resolved
    (m := ChronologicalPrivateSlotCm.bank live ledger) (s := found)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) x <;> first | rfl | cases x)
  have stay : halt.Exec found found [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have skipped := Draw.Block.choose_no (P := appended) (cond := retained) (m := found) rfl stay
  have resolved := reached.seq skipped
  rw [List.append_nil] at resolved
  change ChronologicalPrivateSlotCm.block.Exec (ChronologicalPrivateSlotCm.bank live ledger) found
    used _ at resolved
  have mounted := collector.drawRun resolved (m := scheduled) (s := foundStation N result rows)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro ((_ | _) | _) x <;> first | rfl | cases x)
  exact ⟨used,_,split,by simpa only [ScheduledChronologicalPrivateCm.block,List.nil_append] using ready.draw.seq mounted⟩

private def detect (v : View Tape Cell) := decide (v slot = some (.bit false))

private def wait : Draw.Block Tape :=
  (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

private def finish := Draw.Block.choose detect (Block.clear source).draw wait

private def lap := step.seq finish

def block := lap.again source

private theorem finish_normal (N : ℕ) (now : Bool) (rows : List TenScreenPrivateParityCm.Row)
    (rest fixedN : List Cell) :
    finish.Exec (bank (station N now rows) rest fixedN) (bank (station N now rows) rest fixedN) [] 3 := by
  let s := bank (station N now rows) rest fixedN
  have off : detect (peek s) = false := by cases now <;> rfl
  have stay : wait.Exec s s [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (cond := detect) off stay

private theorem finish_factor (I : Reduced N) (ctx : T) (caps : Caps) (h b : ℕ)
    (counts : Counts) (d : ℕ) (rows : List TenScreenPrivateParityCm.Row) (rest : List Cell) :
    let m := foundStation N (discovered (rawTree I ctx caps h b counts) d) rows
    finish.Exec (bank m rest (TreeIO.tape (num N))) (bank m [] (TreeIO.tape (num N))) []
      (rest.length + 4) := by
  intro m
  have hit : detect (peek (bank m rest (TreeIO.tape (num N)))) = true := rfl
  have wiped := Block.clear_exec (m := bank m rest (TreeIO.tape (num N)))
    (s := bank m [] (TreeIO.tape (num N))) source (a := rest) rfl rfl
    (by rintro (_|b) neq; rfl; cases b <;> first | rfl | exact (neq rfl).elim)
  simpa only [finish, Nat.add_assoc, show (2 : ℕ) + 2 = 4 by rfl] using
    Draw.Block.choose_yes (cond := detect) (D := wait) hit wiped.draw

private theorem keep_travel (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {I : Reduced N} {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh k I caps vs before after)
    (now : Bool) (rows : List TenScreenPrivateParityCm.Row) (rest : List Cell) :
    ∃ last used work, before = used ++ after ∧
      lap.Travel source (bank (station N now rows) (jobs ctx caps vs ++ rest) (TreeIO.tape (num N)))
        (bank (station N last (rows ++ kept vs)) rest (TreeIO.tape (num N))) used work := by
  induction trace generalizing now rows with
  | done bits =>
    refine ⟨now, [], 0, rfl, ?_⟩
    simp only [jobs, kept, List.flatMap_nil, List.filterMap_nil, List.nil_append, List.append_nil]
    exact Draw.Runs.refl _ _
  | @step v vs before middle tail after eligible margin sample report steps ih =>
    obtain ⟨used,work,split,one⟩ := ScheduledPrivateTraceCm.visit_exec rh grh odd installed ctx key
      v eligible margin sample report now rows (jobs ctx caps vs ++ rest)
    have check := finish_normal N v.response.isSome (rows ++ v.kept.toList)
      (jobs ctx caps vs ++ rest) (TreeIO.tape (num N))
    have oneLap := one.seq check
    rw [List.append_nil] at oneLap
    obtain ⟨last,more,debit,suffix,later⟩ := ih v.response.isSome (rows ++ v.kept.toList)
    have moreJobs : bank (station N now rows) (v.frame ctx caps ++ (jobs ctx caps vs ++ rest))
        (TreeIO.tape (num N)) source ≠ [] := by
      change (v.frame ctx caps ++ (jobs ctx caps vs ++ rest)) ≠ []
      simp [Visit.frame, rawFrame, List.append_assoc]
    have a : lap.Exec
      (bank (station N now rows) (v.frame ctx caps ++ (jobs ctx caps vs ++ rest)) (TreeIO.tape (num N)))
      (bank (station N v.response.isSome (rows ++ v.kept.toList)) (jobs ctx caps vs ++ rest)
        (TreeIO.tape (num N))) used (work + 3 + 1) := oneLap
    have total := (a.travel moreJobs).trans later
    refine ⟨last,used++more,work+3+1+2+debit,by rw [split,suffix,List.append_assoc],?_⟩
    have ordered : rows ++ kept (v::vs) = (rows ++ v.kept.toList) ++ kept vs := by
      cases e : v.kept <;> simp [kept, e, List.append_assoc]
    rw [ordered]
    change lap.Travel source
      (bank (station N now rows) ((v.frame ctx caps ++ jobs ctx caps vs) ++ rest) (TreeIO.tape (num N))) _ _ _
    rw [List.append_assoc]
    exact total

/-- Run every supplied accepted raw visit through the stopping loop. -/
theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {I : Reduced N} {caps : Caps} {vs : List (Visit I)} {before after : List Bool}
    (trace : Trace rh grh k I caps vs before after) (now : Bool) (rows : List TenScreenPrivateParityCm.Row) :
    ∃ last used work, before = used ++ after ∧ block.Exec
      (bank (station N now rows) (jobs ctx caps vs) (TreeIO.tape (num N)))
      (bank (station N last (rows ++ kept vs)) [] (TreeIO.tape (num N))) used work := by
  obtain ⟨last,used,work,split,replay⟩ := keep_travel rh grh odd installed ctx key trace now rows []
  rw [List.append_nil] at replay
  exact ⟨last,used,work+1,split,replay.exit rfl⟩

/-- At the first divisor raw slot, preserve the actual divisor reply
and the retained prefix, discard later frames, and stop drawing coins. -/
theorem factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    {I : Reduced N} {caps : Caps} {vs : List (Visit I)} {before middle after : List Bool}
    (trace : Trace rh grh k I caps vs before middle) (now : Bool) (rows : List TenScreenPrivateParityCm.Row)
    (J : Reduced N) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (got : BitTape.Private.Endpoint.result I J = .factor d) (rest : List Cell)
    (margin : BitXUncut.margin N ≤ after.length)
    (draw : BitTape.Private.DrawCode.cursor rh grh k N middle = (some J, after)) :
    let tree := rawTree I ctx caps h b counts
    ∃ used work, before = used ++ after ∧ block.Exec
      (bank (station N now rows) (jobs ctx caps vs ++ (rawFrame tree ++ rest)) (TreeIO.tape (num N)))
      (bank (foundStation N (discovered tree d) (rows ++ kept vs)) [] (TreeIO.tape (num N))) used work := by
  intro tree
  obtain ⟨last,used,work,split,earlier⟩ := keep_travel rh grh odd installed ctx key trace now rows
    (rawFrame tree ++ rest)
  let keptRows := rows ++ kept vs
  have ready := reloadAt I ctx caps h b counts last keptRows rest
  obtain ⟨sampled,_,suffix,found⟩ := factor_slot rh grh odd installed ctx key I J caps h b counts eligible
    d got margin draw keptRows
  have mounted := runLink.drawRun found
    (m := bank (ScheduledChronologicalPrivateCm.initialBank ctx I caps h b counts keptRows) rest (TreeIO.tape (num N)))
    (s := bank (foundStation N (discovered tree d) keptRows) rest (TreeIO.tape (num N)))
    (by intro _; rfl) (by intro _; rfl) (by
      rintro (_|b) x
      · cases x
      · cases b <;> rfl)
  have clear := finish_factor I ctx caps h b counts d keptRows rest
  have lastLap := (ready.draw.seq mounted).seq clear
  rw [List.nil_append, List.append_nil] at lastLap
  have go : bank (station N last keptRows) (rawFrame tree ++ rest) (TreeIO.tape (num N)) source ≠ [] := by
    change (rawFrame tree ++ rest) ≠ []
    simp [rawFrame, List.append_assoc]
  have travel := Draw.Block.Exec.travel (P := lap) lastLap go
  have all := earlier.trans travel
  exact ⟨used++sampled,_,by rw [split,suffix,List.append_assoc],all.exit rfl⟩

end ScheduledPrivateFactorCm

#print axioms ScheduledPrivateFactorCm.accepted
#print axioms ScheduledPrivateFactorCm.factor
