/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedArchiveFrameCm
public import CompactProbeSlotGuardCm
public import CompactSourcePlanCm
public import Batteries.Tactic.OpenPrivate
import all CompactSourcePlanCm

public section

/-! Mount the installed book on the reached archive. Look up the
archive's field and count the actual cached vector before emitting
the corrected Survey frame. -/
noncomputable section
namespace CorrectedArchiveBookMountCm

open BitTape BitXCode BitYCost
open TreeIO (state tape)
open BitTape.Probe.Cache (vec item cons)
open BandArchiveRationalParityCm (Archive)
open CorrectedArchiveFrameCm (Request frame)
open CompactSourcePlanCm (Tape bank bookPort)
open private addPart add_run arm pairLink from CompactSourcePlanCm

set_option maxHeartbeats 2200000
set_option maxRecDepth 28000

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def input (book : T) (archive : Archive) : T := .pair book archive.tree

private def countBody : T :=
  .branch .arg (.literal (num 0)) (.app succCode (.app .self T.arg.snd.snd))

@[expose] def countFee : ℕ → ℕ
  | 0 => 8
  | n + 1 => countFee n + 15 * n.size + 24

private theorem count_vec {n : ℕ} (f : Fin n → T) (outer : T) :
    Within countBody (TreeIO.frame countBody (vec f) outer) (num n) (countFee n) := by
  induction n with
  | zero => exact (Within.arg.no Within.literal).mono (by decide)
  | succ n ih =>
    have head : vec f = cons (f 0) (vec fun j => f j.succ) := by
      rw [vec, List.ofFn_succ]
      rfl
    rw [head]
    let ctx := TreeIO.frame countBody (cons (f 0) (vec fun j => f j.succ)) outer
    have a : Within .arg ctx (cons (f 0) (vec fun j => f j.succ)) 2 := Within.arg
    have rest := Within.app Within.self a.right.right (ih fun j => f j.succ)
    exact (a.yes (BitYPre.succ_apply rest)).mono (by simp only [countFee]; omega)

private def closed : T := .literal (.pair .nil (.bit false))

private def fromCount : T :=
  let saved := T.outer.snd.snd.fst
  let data := T.mk saved.snd (T.mk saved.fst.fst.fst .arg)
  .mk (T.app (.literal CorrectedArchiveFrameCm.program) data).fst (.literal (.bit true))

private def fromVector : T :=
  .branch T.arg.snd closed
    (.app (.lam fromCount) (.app (.literal (.pair countBody .nil)) T.arg.fst))

private def body : T :=
  .app (.lam fromVector) (.app (.literal CompactProbeSlotGuardCm.program) (.mk T.arg.snd.fst.fst T.arg.fst))

def program : T := .pair body .nil

@[expose] def visits (r : Request) :=
  CompactProbeSlotGuardCm.fee r.archive.field + countFee r.count + CorrectedArchiveFrameCm.visits r + 75

@[expose] def savedBook (r : Request) := Wave3GCompactProbeMount.encoded r.fields (some r.probes)

theorem ready (r : Request) :
    Call program (input (savedBook r) r.archive) (.pair (frame r) (.bit true)) (visits r) := by
  apply Call.body
  let start := input (savedBook r) r.archive
  let env := TreeIO.frame body start .nil
  let f := fun j : Fin r.count => item (r.probes r.field j)
  let v := vec f
  let lookup := CompactProbeSlotGuardCm.packed (some v)
  let checked := TreeIO.frame fromVector lookup env
  let sized := TreeIO.frame fromCount (num r.count) checked
  have a : Within .arg env start 2 := Within.arg
  have selected := (CompactProbeSlotGuardCm.counted r.archive.field (savedBook r)).run Within.literal
    (a.right.left.left.mk a.left)
  have same : CompactProbeSlotGuardCm.slot r.archive.field (savedBook r) = some v := by
    rw [r.sameField]
    exact CompactProbeSlotGuardCm.slot_bank (fun i => vec (fun j => item (r.probes i j))) r.field
  rw [same] at selected
  have got : Within .arg checked (.pair v (.bit true)) 2 := Within.arg
  have size := Within.app Within.literal got.left (count_vec f .nil)
  have saved : Within T.outer.snd.snd.fst sized start 6 := Within.outer.right.right.left
  have count : Within .arg sized (num r.count) 2 := Within.arg
  have config := saved.right.mk (saved.left.left.left.mk count)
  have written := (CorrectedArchiveFrameCm.counted r).run Within.literal config
  have openRow := written.left.mk (Within.literal (y := .bit true))
  have finish := got.right.yes (a := closed) (Within.app Within.lam size openRow)
  exact (Within.app Within.lam selected finish).mono (by unfold visits; omega)

theorem no_slot (book : T) (archive : Archive)
    (absent : CompactProbeSlotGuardCm.slot archive.field book = none) :
    Call program (input book archive) (.pair .nil (.bit false))
      (CompactProbeSlotGuardCm.fee archive.field + 30) := by
  apply Call.body
  let env := TreeIO.frame body (input book archive) .nil
  have a : Within .arg env (input book archive) 2 := Within.arg
  have select := (CompactProbeSlotGuardCm.counted archive.field book).run Within.literal
    (a.right.left.left.mk a.left)
  rw [absent] at select
  exact (Within.app Within.lam select (Within.arg.right.no Within.literal)).mono (by omega)

def build := TreeIO.body program

def block := ((addPart bookPort).seq arm).seq (pairLink.subcall build)

@[expose] def mountFee (s : Store FreshSetupEntryCm.Tape Cell) (work : ℕ) :=
  5 * (s bookPort).length + 9 + 1 + 1 + 1 + work

theorem mounted (s : Store FreshSetupEntryCm.Tape Cell) (book : T) (archive : Archive)
    {out : T} {valid : Bool} {steps : ℕ} (resident : s bookPort = tape book)
    (ran : Call program (input book archive) (.pair out (.bit valid)) steps) :
    block.Exec (bank s (tape archive.tree) [] [] []) (bank s (tape out) [] [] (Compact.bin valid.toNat))
      (mountFee s (TreeIO.bill program (input book archive) out valid steps)) := by
  let packed := Cell.bit false :: (s bookPort ++ tape archive.tree)
  have added := add_run s bookPort (tape archive.tree) []
  have mounted : packed = tape (input book archive) := by
    simp [packed, resident, input, tape, TreeIO.word, bits]
  have armed : arm.Exec (bank s packed [] [] []) (bank s packed [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | i)
    · rfl
    · cases i <;> rfl
  have built := pairLink.subrun (TreeIO.one ran) (m := bank s packed [] [] [.bit true])
    (s := bank s (tape out) [] [] (Compact.bin valid.toNat))
    (by intro i; cases i <;> first | rfl | exact mounted.symm)
    (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  exact (added.seq armed).seq built

theorem physical (r : Request) (s : Store FreshSetupEntryCm.Tape Cell)
    (resident : s bookPort = tape (savedBook r)) :
    block.Exec (bank s (tape r.archive.tree) [] [] []) (bank s (tape (frame r)) [] [] [.bit true])
      (mountFee s (TreeIO.bill program (input (savedBook r) r.archive) (frame r) true (visits r))) :=
  mounted s (savedBook r) r.archive resident (ready r)

end CorrectedArchiveBookMountCm

#print axioms CorrectedArchiveBookMountCm.ready
#print axioms CorrectedArchiveBookMountCm.no_slot
#print axioms CorrectedArchiveBookMountCm.physical
