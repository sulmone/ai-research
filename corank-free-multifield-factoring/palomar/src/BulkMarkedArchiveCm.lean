/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkReportPeelCm
public import PairedBandShellCm

public section

/-! Turn a full ordinary bulk report into the marked archive stored
at its canonical field, prime and slope. -/
noncomputable section
namespace BulkMarkedArchiveCm

open BitTape BitXCode BitYCost
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Label)
open FifthPrintedGateWiring (accepts)
open TreeIO (state)

set_option maxRecDepth 28500
set_option maxHeartbeats 4500000

@[expose] def request (ordinary : Archive) (tag : Label) : T := .pair ordinary.tree tag.tree

@[expose] def marked (ordinary : Archive) (tag : Label) : Archive :=
  ⟨tag.field, ordinary.point, true, tag.prime, tag.slope, ordinary.rational,
    BulkReportPeelCm.report tag.prime ordinary.algebraic⟩

private def finish : T :=
  let saved := T.outer.fst
  let previous := saved.fst
  let label := saved.snd
  let oldPoint := previous.fst.snd.fst
  let stamps := (T.literal (.bit true)).mk label.snd
  let metadata := label.fst.mk (oldPoint.mk stamps)
  metadata.mk (previous.snd.fst.mk T.arg)

private def body : T :=
  let full := T.arg.fst.snd.snd
  let tag := T.arg.snd.snd.fst
  let product := T.app (.literal BulkReportPeelCm.program) (full.mk tag)
  (T.app (.lam finish) product).mk (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program
@[expose] def fee (ordinary : Archive) (tag : Label) := BulkReportPeelCm.fee tag.prime ordinary.algebraic.factors+90

theorem counted (ordinary : Archive) (tag : Label) :
    Call program (request ordinary tag) (.pair (marked ordinary tag).tree (.bit true)) (fee ordinary tag) := by
  apply Call.body
  let ρ := TreeIO.frame body (request ordinary tag) .nil
  have x : Within .arg ρ (request ordinary tag) 2 := Within.arg
  have full := x.left.right.right
  have key := x.right.right.left
  have peeled := (BulkReportPeelCm.counted tag.prime ordinary.algebraic.factors).run
    (Within.literal (y:=BulkReportPeelCm.program)) (full.mk key)
  let factors := BitYPrivate.factorsTree (BulkReportPeelCm.remove tag.prime ordinary.algebraic.factors)
  let ctx := TreeIO.frame finish factors ρ
  have data : Within .arg ctx factors 2 := Within.arg
  have old : Within T.outer.fst ctx (request ordinary tag) 4 := Within.outer.left
  have point := old.left.left.right.left
  have label := old.right
  have words := label.left.mk (point.mk ((Within.literal (y:=T.bit true)).mk label.right))
  have packed : Within finish ctx (marked ordinary tag).tree _ :=
    words.mk (old.left.right.left.mk data)
  exact ((Within.app Within.lam peeled packed).mk Within.literal).mono (by unfold fee; omega)

theorem reached (ordinary : Archive) (tag : Label) :
    block.Exec (state (request ordinary tag) true) (state (marked ordinary tag).tree true)
      (TreeIO.bill program (request ordinary tag) (marked ordinary tag).tree true (fee ordinary tag)) :=
  TreeIO.one (counted ordinary tag)

theorem exact_report (ordinary : Archive) (tag : Label) (prime : tag.prime.Prime)
    {hi lo value : ℕ} (full : accepts hi value ordinary.algebraic.factors)
    (hit : ScalarPopulations.hit lo tag.prime value) :
    accepts lo (value/tag.prime) (marked ordinary tag).algebraic.factors :=
  BulkReportPeelCm.complete prime ordinary.algebraic full hit

theorem matched (r : BandShellRequestsCm.Request) (ordinary : Archive) (tag : Label)
    (label : tag ∈ BandShellRequestsCm.labels r) :
    PairedBandShellCm.Match r (marked ordinary tag) := ⟨rfl,tag,label,rfl,rfl,rfl⟩

end BulkMarkedArchiveCm

#print axioms BulkMarkedArchiveCm.reached
#print axioms BulkMarkedArchiveCm.exact_report
