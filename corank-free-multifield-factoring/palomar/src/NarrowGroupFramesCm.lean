/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPaidGroupCm
public import NarrowAddressRequestCm
public import BulkMarkedReportBatchCm
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedReportBatchCm

public section

/-! Mark changes of address in the actual field request stream. -/
noncomputable section
namespace NarrowGroupFramesCm

open BitTape BitXCode BitYCost BitTape.Packing
open Walk (cells Rounds Step)
open TreeIO (tape)
open BitYSource.Rank (Request)
open NarrowAddressRequestCm (word address)
open private append appended from BulkMarkedReportBatchCm
open scoped Classical

set_option maxRecDepth 32500
set_option maxHeartbeats 5400000

structure Job (N : ℕ) where
  ctx : T
  request : Request N

@[expose] def template {N : ℕ} (j : Job N) := Trial.request j.ctx j.request
@[expose] def context (old : Option NarrowAddressRequestCm.Address) (cap : ℕ) :=
  T.pair (old.elim .nil word) (num cap)

@[expose] def groupInput {N : ℕ} (cap : ℕ) (j : Job N) : T :=
  NarrowCensusStartCm.input j.ctx j.request cap

@[expose] def emitted {N : ℕ} (old : Option NarrowAddressRequestCm.Address) (cap : ℕ) (j : Job N) : L :=
  (if old=some (address j.request) then [] else .sep::Packing.segment (groupInput cap j))++
    Packing.segment (template j)

private def encode (x : T) := T.app (.literal (.pair TreeIO.write .nil)) (x.mk (.literal .nil))
private def terminate (x : T) := append (encode x) (.literal (cells [.last]))

private theorem encoding {x ρ v : T} {n : ℕ} (h : Within x ρ v n) :
    Within (encode x) ρ (cells (tape v)) (n+40*TreeIO.width v+5) := by
  have printer := TreeIO.writes v [] .nil
  rw [List.append_nil] at printer
  change Within _ _ (cells (bits (TreeIO.word v))) _
  rw [Walk.cells_bits]
  exact (Within.app Within.literal (h.mk (Within.literal (y:=T.bits []))) printer).mono (by omega)

private theorem terminated {x ρ v : T} {n : ℕ} (h : Within x ρ v n) :
    Within (terminate x) ρ (cells (Packing.segment v)) (n+100*TreeIO.width v+76) := by
  have joined := appended (encoding h) (Within.literal (y:=cells [.last]))
  exact joined.mono (by rw [TreeIO.tape_len]; omega)

private def finish : T :=
  let addr := T.arg.fst.fst
  let job := T.arg.fst.snd
  let cap := T.outer.fst.snd.snd
  let row := terminate job
  let header := ((T.literal (Walk.glyph .sep)).mk (terminate (job.mk cap)))
  let data := T.branch T.arg.snd row (append header row)
  ((data.mk (addr.mk cap))).mk (.literal (.bit false))

private def body : T :=
  let job := T.arg.fst
  let recorded := T.arg.snd.fst
  .app (.lam finish) (.app (.literal NarrowAddressRequestCm.program) (recorded.mk job))

def program : T := .pair body .nil
def block := Walk.block program
@[expose] def visits {N : ℕ} (cap : ℕ) (j : Job N) :=
  NarrowAddressRequestCm.visits j.request+300*(TreeIO.width (template j)+TreeIO.width (groupInput cap j)+1)+400

theorem counted {N : ℕ} (old : Option NarrowAddressRequestCm.Address) (cap : ℕ) (j : Job N) :
    Call program (.pair (template j) (context old cap))
      (.pair (.pair (cells (emitted old cap j)) (context (some (address j.request)) cap))
        (.bit false)) (visits cap j) := by
  apply Call.body
  let ρ := TreeIO.frame body (.pair (template j) (context old cap)) .nil
  have a : Within .arg ρ (.pair (template j) (context old cap)) 2 := Within.arg
  have decoded := (NarrowAddressRequestCm.counted old j.ctx j.request).run Within.literal (a.right.left.mk a.left)
  let x := T.pair (NarrowAddressRequestCm.output j.ctx j.request)
    (.bit (NarrowAddressRequestCm.changed old j.request))
  let frame := TreeIO.frame finish x ρ
  have result : Within .arg frame x 2 := Within.arg
  have mem : Within T.outer.fst.snd.snd frame (num cap) 6 := Within.outer.left.right.right
  have row := terminated result.left.right
  have head : Within ((T.literal (Walk.glyph .sep)).mk
      (terminate (T.arg.fst.snd.mk T.outer.fst.snd.snd))) frame
      (cells (.sep::Packing.segment (groupInput cap j)))
      (1+(2+1+1+6+1+100*TreeIO.width (groupInput cap j)+76)+1) :=
    (Within.literal (y:=Walk.glyph .sep)).mk
      (terminated (v:=groupInput cap j) (result.left.right.mk mem))
  have complete := appended head row
  have saved := result.left.left.mk mem
  have gate := result.right
  let bound := 300*(TreeIO.width (template j)+TreeIO.width (groupInput cap j)+1)+350
  by_cases same : old=some (address j.request)
  · have mark := NarrowAddressRequestCm.same old j.request same
    rw [mark] at gate
    have raw := ((gate.no (b:=append
      ((T.literal (Walk.glyph .sep)).mk (terminate (T.arg.fst.snd.mk T.outer.fst.snd.snd)))
      (terminate T.arg.fst.snd)) row).mk saved).mk (Within.literal (y:=T.bit false))
    have chosen : Within finish frame
      (.pair (.pair (cells (emitted old cap j)) (context (some (address j.request)) cap)) (.bit false)) bound := by
      simpa only [emitted,same,ite_true,List.nil_append,finish,template,context,Option.elim_some] using
        raw.mono (j:=bound) (by unfold bound template; omega)
    exact (Within.app Within.lam decoded chosen).mono (by unfold visits bound;omega)
  · have mark := NarrowAddressRequestCm.different old j.request same
    rw [mark] at gate
    have width : (.sep::Packing.segment (groupInput cap j)).length=TreeIO.width (groupInput cap j)+2 := by
      simp [Packing.segment]
    have raw := ((gate.yes (a:=terminate T.arg.fst.snd) complete).mk saved).mk
      (Within.literal (y:=T.bit false))
    have chosen : Within finish frame
      (.pair (.pair (cells (emitted old cap j)) (context (some (address j.request)) cap)) (.bit false)) bound := by
      simpa only [emitted,ite_eq_right same,finish,template,context,Option.elim_some] using
        raw.mono (j:=bound) (by unfold bound template;rw [width];omega)
    exact (Within.app Within.lam decoded chosen).mono (by unfold visits bound;omega)

@[expose] def stream {N : ℕ} (cap : ℕ) (old : Option NarrowAddressRequestCm.Address) :
    List (Job N) → L
  | []=>[]
  | j::js=>emitted old cap j++stream cap (some (address j.request)) js

@[expose] def last {N : ℕ} (old : Option NarrowAddressRequestCm.Address) :
    List (Job N) → Option NarrowAddressRequestCm.Address
  | []=>old
  | j::js=>last (some (address j.request)) js

theorem reached {N : ℕ} (cap M : ℕ) (js : List (Job N))
    (fits : ∀ j∈js, ∀ old, visits cap j≤M ∧ TreeIO.width (template j)≤M ∧
      TreeIO.width (context old cap)≤M ∧ TreeIO.width (context (some (address j.request)) cap)≤M ∧
      (emitted old cap j).length≤M) (old : Option NarrowAddressRequestCm.Address) :
    block.Exec (Walk.place (batch template js) (context old cap) [])
      (Walk.place (stream cap old js) (context (last old js) cap) []) (Walk.price program M js.length) := by
  apply Walk.Rounds.exec
  induction js generalizing old with
  | nil => exact .stop _
  | cons j js ih =>
    obtain ⟨w,form,capWidth,next,out⟩ := fits j List.mem_cons_self old
    have head : Step program M (template j) (context old cap) (emitted old cap j)
        (context (some (address j.request)) cap) :=
      ⟨_,counted old cap j,w,form,capWidth,next,out⟩
    exact .step head (ih (fun j h=>fits j (List.mem_cons_of_mem _ h)) _)

end NarrowGroupFramesCm

#print axioms NarrowGroupFramesCm.reached
