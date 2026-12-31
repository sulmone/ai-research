module

public import RelaxedDescentCm
public import TerminalLedgerCm
public import Batteries.Tactic.OpenPrivate
import all TerminalLedgerCm

public section

/-! Commit a returned separate-cutoff terminal word with the existing
terminal ledger formatter. -/
noncomputable section
namespace RelaxedLedgerCm

open BitTape
open BitTape.Private.Source (outTree)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open TerminalLedgerCm (Port store address finalSource resultTapes frameCost)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open LateInternalGatePrices (genus)

open private TerminalLedgerCm.sourceLink TerminalLedgerCm.frameLink TerminalLedgerCm.rule
  TerminalLedgerCm.stopped TerminalLedgerCm.format TerminalLedgerCm.PC.first
  TerminalLedgerCm.PC.done from TerminalLedgerCm

set_option autoImplicit false

def block : Draw.Block Port :=
  (Link.drawSub TerminalLedgerCm.sourceLink RelaxedDescentCm.engine).seq
    (Link.call TerminalLedgerCm.frameLink TerminalLedgerCm.rule
      TerminalLedgerCm.PC.first TerminalLedgerCm.PC.done TerminalLedgerCm.stopped).draw

@[expose] def price {N : ℕ} (c : Mount N) (W algCost w : ℕ) : ℕ :=
  RelaxedDescentCm.price c W algCost + 1 +
    frameCost w (RelaxedDescentCm.area c W (RelaxedDescentCm.depth c))

theorem run {N W : ℕ} {c : Mount N} (ready : Ready c W)
    (algCost : ℕ) (reportBound : ∀ R, c.field.Active R →
      RelaxedDescentCm.reportUnit c W * genus R.child ≤ algCost)
    (w p : ℕ) (primeSize : p.size ≤ W) (history : List Cell)
    {bits tail : List Bool} {o : Outcome N Word} (hit : c.top p bits = some (o, tail)) :
    ∃ used, bits = used ++ tail ∧
      block.Exec (store (TreeIO.state (c.field.root p) true) (address w p) history)
        (store (finalSource w p o history) (resultTapes w p o history).2.1
          (resultTapes w p o history).2.2)
        used (price c W algCost w) := by
  obtain ⟨used, split, width, source⟩ := RelaxedDescentCm.run ready algCost reportBound p primeSize hit
  let state := TreeIO.state (outTree o) false
  let before := store state (address w p) history
  let after := store (finalSource w p o history) (resultTapes w p o history).2.1
    (resultTapes w p o history).2.2
  have search := Link.drawRun TerminalLedgerCm.sourceLink source
    (m := store (TreeIO.state (c.field.root p) true) (address w p) history) (s := before)
    (by intro i; rfl) (by intro i; rfl)
    (by
      rintro (i | b) h
      · cases h
      · cases b <;> rfl)
  have appendRow := Link.invoke TerminalLedgerCm.frameLink TerminalLedgerCm.stopped (TerminalLedgerCm.format w p o history) (m := before) (s := after)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i | b) h
      · cases i <;> first | rfl | cases h
      · cases b <;> cases h)
  have joined := search.seq appendRow.draw
  rw [List.append_nil] at joined
  refine ⟨used, split, joined.mono ?_⟩
  unfold price frameCost
  omega

end RelaxedLedgerCm

#print axioms RelaxedLedgerCm.run
