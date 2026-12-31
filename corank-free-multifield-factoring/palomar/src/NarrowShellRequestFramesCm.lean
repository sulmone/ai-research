/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusFieldMountCm
public import BulkMarkedReportBatchCm
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedReportBatchCm

public section

/-! Form shell requests from the algebraic screen archive. -/
noncomputable section
namespace NarrowShellRequestFramesCm

open BitTape BitXCode BitYCost BitTape.Packing
open BandShellRequestsCm (Request)
open Walk (Step cells)
open private append appended from BulkMarkedReportBatchCm
open scoped Classical

set_option maxRecDepth 31000
set_option maxHeartbeats 5300000

@[expose] def raw (r : Option Request) : T := r.elim .nil (fun a=>a.archive.tree)
@[expose] def kept (r : Option Request) : L := r.elim [] (fun a=>Packing.segment (BandShellRequestsCm.input a))
@[expose] def bounds (lo hi : ℕ) := BandLowerDependenciesCm.bounds lo hi

private def body : T :=
  let old := T.arg.fst
  let cap := T.arg.snd
  let wire := ((TreeIO.write.pair .nil).literal.app ((cap.mk old).mk (.literal .nil)))
  let form := append wire (.literal (cells [.last]))
  let data := T.branch old (.literal .nil) form
  (data.mk cap).mk (.literal (.bit false))

def code : T := .pair body .nil
def block := Walk.block code
@[expose] def visits (r : Option Request) :=
  r.elim 12 (fun a=>100*(TreeIO.width (BandShellRequestsCm.input a)+1)+50)

theorem counted (lo hi : ℕ) (r : Option Request)
    (cap : ∀ a∈r.toList,a.lower=lo ∧ a.upper=hi) :
    Call code (.pair (raw r) (bounds lo hi))
      (.pair (.pair (cells (kept r)) (bounds lo hi)) (.bit false)) (visits r) := by
  apply Call.body
  cases r with
  | none =>
    let ρ := TreeIO.frame body (.pair .nil (bounds lo hi)) .nil
    have arg : Within .arg ρ (.pair .nil (bounds lo hi)) 2 := Within.arg
    have checked : Within body ρ (.pair (.pair .nil (bounds lo hi)) (.bit false)) _ :=
      ((arg.left.no Within.literal).mk arg.right).mk Within.literal
    exact checked.mono (by decide)
  | some a =>
    obtain ⟨l,u⟩ := cap a (by simp)
    let ρ := TreeIO.frame body (.pair a.archive.tree (bounds lo hi)) .nil
    have arg : Within .arg ρ (.pair a.archive.tree (bounds lo hi)) 2 := Within.arg
    have formed : Within (T.arg.snd.mk T.arg.fst) ρ (BandShellRequestsCm.input a) 7 := by
      change Within _ _ (.pair (bounds a.lower a.upper) a.archive.tree) _
      rw [l,u]
      exact arg.right.mk arg.left
    have encoded := TreeIO.writes (BandShellRequestsCm.input a) [] .nil
    rw [List.append_nil] at encoded
    have wire := Within.app (Within.literal (y:=T.pair TreeIO.write .nil)) (formed.mk Within.literal) encoded
    have data : Within (T.app (.literal (.pair TreeIO.write .nil))
        ((T.arg.snd.mk T.arg.fst).mk (.literal .nil))) ρ
        (cells (bits (TreeIO.word (BandShellRequestsCm.input a))))
        (1+(7+1+1)+40*TreeIO.width (BandShellRequestsCm.input a)+1) := by
      have empty : T.bits [] = .nil := rfl
      rw [empty] at wire
      simpa only [Walk.cells_bits] using wire
    have packed := appended data (Within.literal (y:=cells [.last]))
    have old : Within T.arg.fst ρ (.pair a.archive.metadata
        (.pair (BitYPrivate.factorsTree a.archive.rational.factors)
          (BitYPrivate.factorsTree a.archive.algebraic.factors))) 3 := arg.left
    have form : Within body ρ (.pair (.pair (cells (kept (some a))) (bounds lo hi)) (.bit false)) _ :=
      ((old.yes packed).mk arg.right).mk Within.literal
    have same : (bits (TreeIO.word (BandShellRequestsCm.input a))).length=
        TreeIO.width (BandShellRequestsCm.input a) := TreeIO.tape_len _
    exact form.mono (by simp only [visits,Option.elim_some]; omega)

theorem reached (lo hi M : ℕ) (rs : List (Option Request))
    (fits : ∀ r∈rs, visits r≤M ∧ TreeIO.width (raw r)≤M ∧
      TreeIO.width (bounds lo hi)≤M ∧ (kept r).length≤M ∧
      ∀ a∈r.toList,a.lower=lo ∧ a.upper=hi) :
    block.Exec (Walk.place (batch raw rs) (bounds lo hi) [])
      (Walk.place (rs.flatMap kept) (bounds lo hi) []) (Walk.price code M rs.length) := by
  apply Walk.Rounds.exec
  apply Walk.all
  intro r mem
  obtain ⟨work,rawWidth,context,data,cap⟩ := fits r mem
  exact ⟨_,counted lo hi r cap,work,rawWidth,context,context,data⟩

theorem chronological (rs : List (Option Request)) :
    rs.flatMap kept = batch BandShellRequestsCm.input (rs.filterMap id) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [kept,batch,ih]

end NarrowShellRequestFramesCm

#print axioms NarrowShellRequestFramesCm.reached
