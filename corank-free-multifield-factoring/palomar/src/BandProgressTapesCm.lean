/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedBandHandoffCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! Roll the two frontier ledgers after a completed band. Archive
older rows and the original tagged demand stream on separate tapes. -/
noncomputable section
namespace BandProgressTapesCm

open BitTape BitXCode BitTape.Packing
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxHeartbeats 6500000
set_option maxRecDepth 26000

inductive Port where
  | prior | current | history | context | window | width | demands | provenance
  deriving DecidableEq

@[expose] instance : Fintype Port :=
  ⟨{.prior, .current, .history, .context, .window, .width, .demands, .provenance}, by
    intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (prior current history context window width demands provenance : A) : Port → A
  | .prior => prior
  | .current => current
  | .history => history
  | .context => context
  | .window => window
  | .width => width
  | .demands => demands
  | .provenance => provenance

private def archiveLink : Link Once.Port Port where
  toSlot | .x => some .prior | .out => some .history
  fromSlot | .prior => some .x | .history => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def archive := archiveLink.subcall Wire.Cat.block

private def roll := Block.move (.current : Port) .prior (by decide)

private def logLink (width : Bool) : Link Bool Port where
  toSlot
    | false => some (if width then .width else .demands)
    | true => some .provenance
  fromSlot
    | .width => if width then some false else none
    | .demands => if width then none else some false
    | .provenance => some true
    | _ => none
  forward := by intro i j h; cases width <;> cases i <;> cases h <;> rfl
  backward := by intro i j h; cases width <;> cases i <;> cases h <;> rfl

private def logPart (width : Bool) := (logLink width).subcall (transfer (some .sep))

private def delimit := Order.Control.one (fun (_ : View Port Cell) p =>
  match p with | .provenance => .push .sep | _ => .stay)

private def log := ((logPart true).seq delimit).seq ((logPart false).seq delimit)

private def clean := (Block.clear (.context : Port)).seq (Block.clear (.window : Port))

def block := ((archive.seq roll).seq log).seq clean

/-- The tagged demand stream and its actual tree-coded width are saved
verbatim. A pair of separators delimits each part on the backward log. -/
@[expose] def tagged (width demands : List Cell) : List Cell := width ++ [.sep, .sep] ++ demands ++ [.sep, .sep]

@[expose] def fee (prior current context window width demands : List Cell) : ℕ :=
  2 * prior.length + 2 + 1 + (4 * current.length + 7) + 1 +
    ((width.length + 1 + 1 + 1) + 1 + (demands.length + 1 + 1 + 1)) + 1 +
    (context.length + 2 + 1 + (window.length + 2))

private theorem retained (prior current history context window width demands provenance : List Cell) :
    (archive.seq roll).Exec (bank prior current history context window width demands provenance)
      (bank current [] (prior ++ history) context window width demands provenance)
      (2 * prior.length + 2 + 1 + (4 * current.length + 7)) := by
  let initial := bank prior current history context window width demands provenance
  let archived := bank [] current (prior ++ history) context window width demands provenance
  let rolled := bank current [] (prior ++ history) context window width demands provenance
  have a := archiveLink.subrun (Wire.Cat.exec prior history) (m := initial) (s := archived)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have b := Block.move_exec .current .prior (by decide) (m := archived) (s := rolled) (a := current)
    rfl rfl rfl rfl (by
      intro i h j
      cases i <;> first | rfl | exact (h rfl).elim | exact (j rfl).elim)
  exact a.seq b

private theorem recorded (prior hist context window width demands provenance : List Cell) :
    log.Exec (bank prior [] hist context window width demands provenance)
      (bank prior [] hist context window [] [] ((tagged width demands).reverse ++ provenance))
      ((width.length + 1 + 1 + 1) + 1 + (demands.length + 1 + 1 + 1)) := by
  let after (wd req prov : List Cell) := bank prior [] hist context window wd req prov
  let head := Cell.sep :: width.reverse ++ provenance
  let marked := Cell.sep :: head
  let tail := Cell.sep :: demands.reverse ++ marked
  let recorded := Cell.sep :: tail
  have c := (logLink true).subrun (transferExec (some .sep) width provenance)
    (m := after width demands provenance) (s := after [] demands head)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have d : delimit.Exec (after [] demands head) (after [] demands marked) 1 := by
    apply Order.Control.exec
    intro i
    cases i <;> rfl
  have e := (logLink false).subrun (transferExec (some .sep) demands marked)
    (m := after [] demands marked) (s := after [] [] tail)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have f : delimit.Exec (after [] [] tail) (after [] [] recorded) 1 := by
    apply Order.Control.exec
    intro i
    cases i <;> rfl
  have same : recorded = (tagged width demands).reverse ++ provenance := by
    simp [recorded, tail, marked, head, tagged, List.reverse_append, List.append_assoc]
  rw [← same]
  exact (c.seq d).seq (e.seq f)

private theorem cleared (prior hist context window provenance : List Cell) :
    clean.Exec (bank prior [] hist context window [] [] provenance)
      (bank prior [] hist [] [] [] [] provenance) (context.length + 2 + 1 + (window.length + 2)) := by
  let after (ctx win : List Cell) := bank prior [] hist ctx win [] [] provenance
  have ctx := Block.clear_exec .context (m := after context window) (s := after [] window) (a := context)
    rfl rfl (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have win := Block.clear_exec .window (m := after [] window) (s := after [] []) (a := window)
    rfl rfl (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  exact ctx.seq win

theorem run (prior current history context window width demands provenance : List Cell) :
    block.Exec (bank prior current history context window width demands provenance)
      (bank current [] (prior ++ history) [] [] [] [] ((tagged width demands).reverse ++ provenance))
      (fee prior current context window width demands) :=
  ((retained prior current history context window width demands provenance).seq
    (recorded current (prior ++ history) context window width demands provenance)).seq
      (cleared current (prior ++ history) context window ((tagged width demands).reverse ++ provenance))

end BandProgressTapesCm

#print axioms BandProgressTapesCm.run
