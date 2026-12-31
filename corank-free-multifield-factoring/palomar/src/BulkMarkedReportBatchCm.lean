/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMarkedRadixEmitCm
import all BandShellRequestsCm
import all Wave3GCRTParityRow

public section

/-! Extract the actual shell labels from one completed ordinary bulk
report and emit its bounded radix records. Iteration over the whole
census uses the sequential framed walker. -/
noncomputable section
namespace BulkMarkedReportBatchCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitTape.Packing.Walk (cells Step)
open BandShellRequestsCm (Request Label labels)
open BitYProbeCount (packList)
open BulkMarkedRadixEmitCm (Job)

set_option maxRecDepth 32500
set_option maxHeartbeats 5400000

structure Report where
  shell : Request
  width : ℕ
  fit : ∀ l∈labels shell, BulkMarkedDictionaryCm.key l<2^width

@[expose] def item (r : Report) (l : Label) (mem : l∈labels r.shell) : Job :=
  ⟨r.shell.archive,l,r.shell.lower,r.width,r.fit l mem⟩

@[expose] def jobs (r : Report) := (labels r.shell).attach.map (fun a=>item r a.1 a.2)
@[expose] def context (r : Report) : T := .pair r.shell.archive.tree (.pair (num r.shell.lower) (num r.width))
@[expose] def input (r : Report) := BandShellRequestsCm.input r.shell
@[expose] def output (r : Report) := (jobs r).flatMap BulkMarkedRadixEmitCm.output

private def append (a b : T) :=
  let rev := T.literal (.pair Packing.rev .nil)
  T.app rev ((T.app rev (a.mk (.literal .nil))).mk b)

private theorem appended {ρ a b : T} {as bs : L} {i j : ℕ}
    (front : Within a ρ (cells as) i) (tail : Within b ρ (cells bs) j) :
    Within (append a b) ρ (cells (as++bs)) (i+j+60*(as.length+1)+10) := by
  have back := Packing.rev_count as [] .nil
  rw [List.append_nil] at back
  have backwards := Within.app Within.literal (front.mk (Within.literal (y:=T.nil))) back
  have forwards := Packing.rev_count as.reverse bs .nil
  rw [List.reverse_reverse,List.length_reverse] at forwards
  exact (Within.app Within.literal (backwards.mk tail) forwards).mono (by omega)

private def foldCode : T :=
  let ctx := T.arg.fst
  let pending := T.arg.snd
  let x := (ctx.fst.mk pending.fst).mk ctx.snd.fst
  let built := T.app (.literal BulkMarkedRadixEmitCm.code) (x.mk ctx.snd.snd)
  let rest := T.app .self (ctx.mk pending.snd)
  .branch pending (.literal .nil) (append built.fst.fst rest)

private def fee : List Job → ℕ
  | [] => 10
  | j::js => fee js+BulkMarkedRadixEmitCm.visits j+
    60*((BulkMarkedRadixEmitCm.output j).length+1)+100

private theorem folded (r : Report) (js : List Job) (e : T)
    (agrees : ∀ j∈js, j.ordinary=r.shell.archive ∧ j.lower=r.shell.lower ∧ j.width=r.width) :
    Within foldCode (TreeIO.frame foldCode
      (.pair (context r) (packList (js.map (fun j=>j.tag.tree)))) e)
      (cells (js.flatMap BulkMarkedRadixEmitCm.output)) (fee js) := by
  induction js with
  | nil => exact (Within.arg.right.no Within.literal).mono (by decide)
  | cons j js ih =>
    let ρ := TreeIO.frame foldCode
      (.pair (context r) (packList ((j::js).map (fun j=>j.tag.tree)))) e
    have arg : Within .arg ρ (.pair (context r) (packList ((j::js).map (fun j=>j.tag.tree)))) 2 :=
      Within.arg
    obtain ⟨a,b,c⟩ := agrees j List.mem_cons_self
    have packed := ((arg.left.left.mk arg.right.left).mk arg.left.right.left).mk arg.left.right.right
    have x : Within (((T.arg.fst.fst.mk T.arg.snd.fst).mk T.arg.fst.snd.fst).mk T.arg.fst.snd.snd)
        ρ (BulkMarkedRadixEmitCm.env j) 21 := by
      simpa only [BulkMarkedRadixEmitCm.env,BulkMarkedRadixEmitCm.input,BulkMarkedRadixEmitCm.ctx,
        BulkMarkedArchiveCm.request,a,b,c] using packed
    have made := (BulkMarkedRadixEmitCm.counted j).run Within.literal x
    have rest := Within.app Within.self (arg.left.mk arg.right.right)
      (ih (fun j h=>agrees j (List.mem_cons_of_mem _ h)))
    exact (arg.right.yes (appended made.left.left rest)).mono (by simp only [fee]; omega)

private def body : T :=
  let r := T.arg.fst
  let w := T.arg.snd
  let archive := r.snd
  let lower := r.fst.fst
  let context := archive.mk (lower.mk w)
  let queue := (T.app (.literal BandShellRequestsCm.producer) r).fst
  let data := T.app (.lam foldCode) (context.mk queue)
  (data.mk w).mk (.literal (.bit false))

def program : T := .pair body .nil
def visits (r : Report) := fee (jobs r)+BandShellRequestsCm.visits r.shell+40

private theorem queueShape (r : Report) :
    (jobs r).map (fun j=>j.tag.tree) = (labels r.shell).map Label.tree := by
  simp [jobs,item,List.map_map,Function.comp_def]

theorem counted (r : Report) :
    Call program (.pair (input r) (num r.width))
      (.pair (.pair (cells (output r)) (num r.width)) (.bit false)) (visits r) := by
  apply Call.body
  let ρ := TreeIO.frame body (.pair (input r) (num r.width)) .nil
  have arg : Within .arg ρ (.pair (input r) (num r.width)) 2 := Within.arg
  have packed := arg.left.right.mk (arg.left.left.left.mk arg.right)
  have labelsCall : Call BandShellRequestsCm.producer (input r)
      (.pair (packList ((labels r.shell).map Label.tree)) (.bit false))
      (BandShellRequestsCm.visits r.shell+2) :=
    Call.body ((BandShellRequestsCm.counted r.shell BandShellRequestsCm.producer).mk Within.literal)
  have ready := (labelsCall.run Within.literal arg.left).left
  rw [←queueShape r] at ready
  have jobsFit : ∀ j∈jobs r, j.ordinary=r.shell.archive ∧ j.lower=r.shell.lower ∧ j.width=r.width := by
    intro j mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl,rfl,rfl⟩
  have walk := Within.app Within.lam (packed.mk ready) (folded r (jobs r) ρ jobsFit)
  exact ((walk.mk arg.right).mk Within.literal).mono (by unfold visits; omega)

def block := Walk.block program
def price (M n : ℕ) := Walk.price program M n

theorem reached (batchRows : List Report) (w M : ℕ)
    (fit : ∀ r∈batchRows, r.width=w ∧ visits r≤M ∧ TreeIO.width (input r)≤M ∧
      TreeIO.width (num w)≤M ∧ (output r).length≤M) :
    block.Exec (Walk.place (batch input batchRows) (num w) [])
      (Walk.place (batchRows.flatMap output) (num w) []) (price M batchRows.length) := by
  apply Walk.Rounds.exec
  apply Walk.all
  intro r mem
  obtain ⟨same,v,i,z,o⟩ := fit r mem
  have run := counted r
  rw [same] at run
  exact ⟨_,run,v,i,z,z,o⟩

end BulkMarkedReportBatchCm

#print axioms BulkMarkedReportBatchCm.reached
