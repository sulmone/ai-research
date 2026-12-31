/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSourceTicketCellsCm
public import BulkMarkedReportBatchCm
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedReportBatchCm

public section

/-! Read actual source-shell reports and produce the unnumbered
ticket records in their original source and label order. -/
noncomputable section
namespace NarrowSourceTicketBatchCm

open BitTape BitXCode BitYCost BitTape.Packing
open BandShellRequestsCm (Request Label labels)
open BitYProbeCount (packList)
open NarrowSourceTicketCellsCm (Job)
open Walk (cells Step)
open private append appended from BulkMarkedReportBatchCm

set_option maxRecDepth 31500
set_option maxHeartbeats 5100000

structure Report where
  shell : Request
  w : ℕ
  fits : ∀ l∈labels shell,BulkMarkedDictionaryCm.key l<2^w

@[expose] def items (r : Report) :=
  (labels r.shell).attach.map (fun a=>Job.mk a.1 r.w (r.fits a.1 a.2))

@[expose] def output (r : Report) := Tickets.plain r.w (BulkMarkedRadixCm.keys (labels r.shell))

private def emitAll : T :=
  let w := T.arg.fst
  let labels := T.arg.snd
  let head := T.app (.literal NarrowSourceTicketCellsCm.code) (labels.fst.mk w)
  let tail := T.app .self (w.mk labels.snd)
  .branch labels (.literal .nil) (append head tail)

private def fees : List Job → ℕ
  | [] => 10
  | a::as => fees as+NarrowSourceTicketCellsCm.visits a+
      60*((NarrowSourceTicketCellsCm.output a).length+1)+50

private theorem runs (w : ℕ) (xs : List Job) (c : T) (same : ∀ x∈xs,x.w=w) :
    Within emitAll (TreeIO.frame emitAll (.pair (num w) (packList (xs.map (fun x=>x.label.tree)))) c)
      (cells (xs.flatMap NarrowSourceTicketCellsCm.output)) (fees xs) := by
  induction xs with
  | nil => exact (Within.arg.right.no Within.literal).mono (by decide)
  | cons x xs ih =>
    let ρ := TreeIO.frame emitAll (.pair (num w) (packList ((x::xs).map (fun x=>x.label.tree)))) c
    have arg : Within .arg ρ (.pair (num w) (packList ((x::xs).map (fun x=>x.label.tree)))) 2 := Within.arg
    have piece : Within (T.arg.snd.fst.mk T.arg.fst) ρ (NarrowSourceTicketCellsCm.packet x) 8 := by
      rw [NarrowSourceTicketCellsCm.packet,same x List.mem_cons_self]
      exact arg.right.left.mk arg.left
    have first := (NarrowSourceTicketCellsCm.counted x).run Within.literal piece
    have following := Within.app Within.self (arg.left.mk arg.right.right)
      (ih (fun x mem=>same x (List.mem_cons_of_mem _ mem)))
    exact (arg.right.yes (appended first following)).mono (by simp only [fees]; omega)

private theorem labels_shape (r : Report) :
    (items r).map (fun a=>a.label.tree)=(labels r.shell).map Label.tree := by
  simp [items,List.map_map,Function.comp_def]

private theorem ticket_shape (r : Report) :
    (items r).flatMap NarrowSourceTicketCellsCm.output=output r := by
  unfold items output NarrowSourceTicketCellsCm.output Tickets.plain BulkMarkedRadixCm.keys
  simp [List.flatMap_map,List.flatMap_cons]

private def body : T :=
  let source := T.arg.fst
  let w := T.arg.snd
  let labels := (T.app (.literal BandShellRequestsCm.producer) source).fst
  let result := T.app (.lam emitAll) (w.mk labels)
  (result.mk w).mk (.literal (.bit false))

def program : T := .pair body .nil
def visits (r : Report) := fees (items r)+BandShellRequestsCm.visits r.shell+30
def block := Walk.block program
def price (W n : ℕ) := Walk.price program W n

theorem counted (r : Report) :
    Call program (.pair (BandShellRequestsCm.input r.shell) (num r.w))
      (.pair (.pair (cells (output r)) (num r.w)) (.bit false)) (visits r) := by
  apply Call.body
  let ρ := TreeIO.frame body (.pair (BandShellRequestsCm.input r.shell) (num r.w)) .nil
  have arg : Within .arg ρ (.pair (BandShellRequestsCm.input r.shell) (num r.w)) 2 := Within.arg
  have loaded : Call BandShellRequestsCm.producer (BandShellRequestsCm.input r.shell)
      (.pair (packList ((labels r.shell).map Label.tree)) (.bit false))
      (BandShellRequestsCm.visits r.shell+2) :=
    Call.body ((BandShellRequestsCm.counted r.shell BandShellRequestsCm.producer).mk Within.literal)
  have can := (loaded.run Within.literal arg.left).left
  rw [←labels_shape r] at can
  have same : ∀ j∈items r,j.w=r.w := by
    intro j mem
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have data := runs r.w (items r) ρ same
  rw [ticket_shape r] at data
  exact ((Within.app Within.lam (arg.right.mk can) data).mk arg.right |>.mk Within.literal).mono
    (by unfold visits; omega)

theorem reached (rs : List Report) (w M : ℕ)
    (fit : ∀ r∈rs,r.w=w ∧ visits r≤M ∧ TreeIO.width (BandShellRequestsCm.input r.shell)≤M ∧
      TreeIO.width (num w)≤M ∧ (output r).length≤M) :
    block.Exec (Walk.place (batch (fun r=>BandShellRequestsCm.input r.shell) rs) (num w) [])
      (Walk.place (rs.flatMap output) (num w) []) (price M rs.length) := by
  apply Walk.Rounds.exec
  apply Walk.all
  intro r mem
  obtain ⟨same,vis,inFits,contextFits,outFits⟩ := fit r mem
  have call := counted r
  rw [same] at call
  exact ⟨_,call,vis,inFits,contextFits,contextFits,outFits⟩

end NarrowSourceTicketBatchCm

#print axioms NarrowSourceTicketBatchCm.reached
