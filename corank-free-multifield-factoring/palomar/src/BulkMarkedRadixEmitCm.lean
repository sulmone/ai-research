/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMarkedRadixCm
public import BitTapePackFast
public import Batteries.Tactic.OpenPrivate
import all BitTapePackFast
public import BulkMarkedDictionaryCm
import all BulkMarkedDictionaryCm

public section

/-! Generate a radix record only when the divided report passes its
lower cutoff. The tree evaluator sees a single report and label. -/
noncomputable section
namespace BulkMarkedRadixEmitCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open BitTape.Packing.Walk (cells)
open BandShellRequestsCm (Label)
open BandArchiveRationalParityCm (Archive)
open BulkMarkedDictionaryCm (key encodeFee)
open private encoded encode from BulkMarkedDictionaryCm

set_option maxRecDepth 32500
set_option maxHeartbeats 5400000

structure Job where
  ordinary : Archive
  tag : Label
  lower : ℕ
  width : ℕ
  fits : key tag < 2^width

@[expose] def Job.marked (r : Job) := BulkMarkedArchiveCm.marked r.ordinary r.tag
@[expose] def Job.good (r : Job) := BulkReportCutoffCm.bounded r.lower r.marked.algebraic.factors

@[expose] def input (r : Job) : T :=
  .pair (BulkMarkedArchiveCm.request r.ordinary r.tag) (num r.lower)

@[expose] def ctx (r : Job) : T := num r.width
@[expose] def env (r : Job) := T.pair (input r) (ctx r)

@[expose] def room (r : Job) :=
  r.width+TreeIO.width r.marked.tree+BulkMarkedArchiveCm.fee r.ordinary r.tag+
    BulkReportCutoffCm.fee r.lower r.marked.algebraic.factors+encodeFee r.tag 5+150

@[expose] def output (r : Job) : L :=
  if r.good then BitTape.input r.width [(key r.tag,TreeIO.word r.marked.tree)] else []

private theorem markedFast : Fast env room (fun r => r.marked.tree) := by
  let p := T.app (.literal BulkMarkedArchiveCm.program) T.arg.fst.fst
  refine ⟨p.fst,fun r=>BulkMarkedArchiveCm.fee r.ordinary r.tag+8,
    Small.scale.mono (fun r=>by unfold room; omega),?_⟩
  intro r outer
  have a : Within .arg (T.pair (env r) outer) (env r) 2 := Within.arg
  have run := (BulkMarkedArchiveCm.counted r.ordinary r.tag).run Within.literal a.left.left
  exact run.left.mono (by dsimp only; omega)

private theorem acceptsFast : Fast env room (fun r => .bit r.good) := by
  obtain ⟨p,c,priced,ran⟩ := markedFast
  let f (r : Job) := BulkReportCutoffCm.fee r.lower r.marked.algebraic.factors+15
  have small : Small room f := Small.scale.mono (fun r=>by unfold room f; omega)
  refine ⟨T.app (.literal BulkReportCutoffCm.program) (p.snd.snd.mk T.arg.fst.snd),
    (fun r=>c r+f r),priced.add small,?_⟩
  intro r outer
  have a : Within .arg (T.pair (env r) outer) (env r) 2 := Within.arg
  have cap : Within T.arg.fst.snd (T.pair (env r) outer) (num r.lower) 4 := a.left.right
  have factors : Within p.snd.snd (T.pair (env r) outer)
      (BitYPrivate.factorsTree r.marked.algebraic.factors) (c r+1+1) := (ran r outer).right.right
  have checked := (BulkReportCutoffCm.counted r.lower r.marked.algebraic.factors).run
    (Within.literal (y:=BulkReportCutoffCm.program)) (factors.mk cap)
  exact checked.mono (by dsimp only [f]; omega)

private theorem keyFast : Num env room (fun r => key r.tag) := by
  refine ⟨Small.scale.mono (fun r=>?_),?_⟩
  · exact (Nat.size_le.mpr r.fits).trans (by unfold room; omega)
  · refine ⟨encode T.arg.fst.fst.snd,(fun r=>encodeFee r.tag 5),
      Small.scale.mono (fun r=>by unfold room; omega),?_⟩
    intro r outer
    have arg : Within .arg (T.pair (env r) outer) (env r) 2 := Within.arg
    exact encoded (arg.left.left.right.mono (show 5≤5 from le_rfl))

private theorem payloadFast : Fast env room (fun r => cells (bits (TreeIO.word r.marked.tree))) := by
  obtain ⟨p,c,pc,ran⟩ := markedFast
  refine ⟨T.app (.literal (.pair TreeIO.write .nil)) (p.mk (.literal .nil)),
    fun r=>c r+40*TreeIO.width r.marked.tree+5,
    (pc.add ((Small.const 40).mul (Small.scale.mono (fun r=>by unfold room; omega)))).add (.const 5),?_⟩
  intro r outer
  have wrote := TreeIO.writes r.marked.tree [] .nil
  rw [List.append_nil] at wrote
  change Within _ _ (cells (bits (TreeIO.word r.marked.tree))) _
  rw [Walk.cells_bits]
  exact (Within.app Within.literal ((ran r outer).mk Within.literal) wrote).mono (by dsimp only; omega)

private theorem packetFast : Emits input ctx room output ctx := by
  have base : Fast env room env := Fast.input
  have w : Num env room Job.width :=
    Num.of_small (Small.scale.mono (fun r=>by unfold room; omega)) base.right
  have keyBits := Packing.low_fast keyFast w
    (Small.scale.mono (fun r=>by unfold room; omega)) Job.fits
  have tail := Packing.append (a:=fun r : Job=>bits (TreeIO.word r.marked.tree)) (by
    simpa only [bits,List.length_map,TreeIO.width] using
      (Small.scale.mono (fun r : Job=>show TreeIO.width r.marked.tree≤room r by unfold room; omega)))
    payloadFast (Fast.const (cells [.last]))
  have full := Packing.append (a:=fun r=>bits (low (key r.tag) r.width))
    (by simpa [bits,low] using (Small.scale.mono (fun r : Job=>show r.width≤room r by unfold room; omega)))
    keyBits (Packing.cons .mark (Packing.cons .sep tail))
  have either := BitYProbeCount.chooseBit acceptsFast full (Fast.const (cells []))
  apply (either.pair base.right).output_eq
  intro r
  cases good : r.good <;> simp [output,good,BitTape.input,BitTape.block,BitTape.stage,BitTape.pack,low,high,digits,bits]

def code := packetFast.code
def visits (j : Job) := (room j+2)^BitYSeed.exp packetFast+2

theorem counted (j : Job) :
    Call code (env j) (.pair (.pair (cells (output j)) (ctx j)) (.bit false)) (visits j) := by
  apply Call.body
  exact ((BitYSeed.priced packetFast j code).mk Within.literal).mono (by unfold visits; omega)

def block := Walk.block packetFast.code
def price (M n : ℕ) := Walk.price packetFast.code (packetFast.fee M) n

theorem reached (jobs : List Job) (w M : ℕ)
    (fit : ∀ j∈jobs, j.width=w ∧ room j≤M ∧ TreeIO.width (input j)≤M ∧
      TreeIO.width (ctx j)≤M ∧ (output j).length≤M) :
    block.Exec (Walk.place (batch input jobs) (num w) [])
      (Walk.place (jobs.flatMap output) (num w) []) (price M jobs.length) := by
  apply Walk.Rounds.exec
  apply Walk.all
  intro j mem
  obtain ⟨same,r,x,c,y⟩ := fit j mem
  have step := packetFast.step j r x c c y
  simpa only [ctx,same] using step

end BulkMarkedRadixEmitCm

#print axioms BulkMarkedRadixEmitCm.reached
