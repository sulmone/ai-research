/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMatchedOrdinaryCm
public import BitTapePackFast
import all BitTapePackFast

public section

/-! Emit one chronological target-keyed row for each actual successful
source/bulk reply. An exhausted source emits no radix row. -/
noncomputable section
namespace NarrowBandTargetRowsCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open BitTape.Packing.Walk (cells)
open NarrowSourceRepliesCm (Item)
open BandArchiveRationalParityCm (Archive)

set_option maxRecDepth 35000
set_option maxHeartbeats 5200000

def record (s : Item) : Option Row :=
  s.bulk.map (fun _ => (s.source.archive.parent,TreeIO.word s.reply))

def rows (items : List Item) : List Row := items.filterMap record

def key (s : Item) := (record s).map Prod.fst |>.getD 0

structure Job where
  item : Item
  width : ℕ
  fits : item.source.archive.parent < 2^width

@[expose] def input (j : Job) : T := j.item.reply
@[expose] def context (j : Job) : T := num j.width
@[expose] def env (j : Job) : T := .pair (input j) (context j)
@[expose] def room (j : Job) : ℕ := j.width + TreeIO.width (input j) + 32
def output (j : Job) : L := BitTape.input j.width (record j.item).toList

private theorem keyFit (j : Job) : key j.item < 2^j.width := by
  cases h : j.item.bulk with
  | none => simpa only [key,record,h,Option.map_none,Option.getD_none] using
      (Nat.pow_pos (show 0 < 2 by decide) : 0<2^j.width)
  | some b => simpa only [key,record,h,Option.map_some,Option.getD_some] using j.fits

private theorem presence : Fast env room (fun j=>.bit j.item.bulk.isSome) := by
  let cond := T.arg.fst
  refine ⟨T.branch cond (.literal (.bit false)) (.literal (.bit true)),fun _=>12,.const 12,?_⟩
  intro j outer
  have a : Within .arg (T.pair (env j) outer) (env j) 2 := Within.arg
  cases h : j.item.bulk with
  | none =>
    have empty : input j=.nil := by simp [input,Item.reply,h,NarrowSourceRepliesPairCm.reply]
    have test := a.left
    change Within cond _ (input j) _ at test
    rw [empty] at test
    change Within _ _ (.bit j.item.bulk.isSome) 12
    rw [h]
    exact (test.no Within.literal).mono (by decide)
  | some b =>
    have pair : input j=PairedBandShellCm.pairReply j.item.source.archive.tree b.tree .nil := by
      simp [input,Item.reply,h,NarrowSourceRepliesPairCm.reply]
    have test := a.left
    change Within cond _ (input j) _ at test
    rw [pair] at test
    change Within _ _ (.bit j.item.bulk.isSome) 12
    rw [h]
    exact (test.yes Within.literal).mono (by decide)

private theorem parent : Num env room (fun j=>key j.item) := by
  let cond := T.arg.fst
  let path := cond.fst.fst.fst.snd.snd.snd.fst
  refine ⟨Small.scale.mono (fun j=>(Nat.size_le.mpr (keyFit j)).trans (by unfold room; omega)),
    ⟨T.branch cond (.literal (num 0)) path,fun _=>28,.const 28,?_⟩⟩
  intro j outer
  have a : Within .arg (T.pair (env j) outer) (env j) 2 := Within.arg
  have test := a.left
  change Within cond _ (input j) _ at test
  cases h : j.item.bulk with
  | none =>
    have empty : input j=.nil := by simp [input,Item.reply,h,NarrowSourceRepliesPairCm.reply]
    rw [empty] at test
    change Within _ _ (num (key j.item)) _
    simp only [key,record,h,Option.map_none,Option.getD_none]
    exact (test.no Within.literal).mono (by decide)
  | some b =>
    have pair : input j=PairedBandShellCm.pairReply j.item.source.archive.tree b.tree .nil := by
      simp [input,Item.reply,h,NarrowSourceRepliesPairCm.reply]
    rw [pair] at test
    have read := test.left.left.left.right.right.right.left
    change Within path _ (num j.item.source.archive.parent) _ at read
    simp only [key,record,h,Option.map_some,Option.getD_some]
    exact (test.yes read).mono (by decide)

private theorem data : Fast env room (fun j=>cells (bits (TreeIO.word (input j)))) := by
  refine ⟨T.app (.literal (.pair TreeIO.write .nil)) (T.arg.fst.mk (.literal .nil)),
    (fun j=>40*TreeIO.width (input j)+16),
    ((Small.const 40).mul (Small.scale.mono (fun j=>by unfold room; omega))).add (.const 16),?_⟩
  intro j outer
  have a : Within .arg (T.pair (env j) outer) (env j) 2 := Within.arg
  have wrote := TreeIO.writes (input j) [] .nil
  rw [List.append_nil] at wrote
  change Within _ _ (cells (bits (TreeIO.word (input j)))) (40*TreeIO.width (input j)+16)
  rw [Walk.cells_bits]
  exact (Within.app Within.literal (a.left.mk Within.literal) wrote).mono (by omega)

private theorem emitter : Emits input context room output context := by
  have base : Fast env room env := Fast.input
  have w : Num env room Job.width :=
    Num.of_small (Small.scale.mono (fun j=>by unfold room; omega)) base.right
  have keyBits := Packing.low_fast parent w
    (Small.scale.mono (fun j=>by unfold room; omega)) keyFit
  have tail := Packing.append (a:=fun j : Job=>bits (TreeIO.word (input j))) (by
    simpa only [bits,List.length_map,TreeIO.width] using
      (Small.scale.mono (fun j : Job=>show TreeIO.width (input j)≤room j by unfold room; omega)))
    data (Fast.const (cells [.last]))
  have full := Packing.append (a:=fun j=>bits (low (key j.item) j.width))
    (by simpa [bits,low] using (Small.scale.mono (fun j : Job=>show j.width≤room j by unfold room; omega)))
    keyBits (Packing.cons .mark (Packing.cons .sep tail))
  have either := BitYProbeCount.chooseBit presence full (Fast.const (cells []))
  apply (either.pair base.right).output_eq
  intro j
  cases h : j.item.bulk <;> simp [output,input,key,record,h,BitTape.input,BitTape.block,BitTape.stage,
    BitTape.pack,low,high,digits,bits]

def block := Walk.block emitter.code
def price (M n : ℕ) := Walk.price emitter.code (emitter.fee M) n

theorem reached (jobs : List Job) (w M : ℕ)
    (fit : ∀ j∈jobs, j.width=w ∧ room j≤M ∧ TreeIO.width (input j)≤M ∧
      TreeIO.width (context j)≤M ∧ (output j).length≤M) :
    block.Exec (Walk.place (batch input jobs) (num w) [])
      (Walk.place (BitTape.input w (rows (jobs.map Job.item))) (num w) []) (price M jobs.length) := by
  have ran : block.Exec (Walk.place (batch input jobs) (num w) [])
      (Walk.place (jobs.flatMap output) (num w) []) (price M jobs.length) := by
    apply Walk.Rounds.exec
    apply Walk.all
    intro j mem
    obtain ⟨same,r,x,c,y⟩ := fit j mem
    have step := emitter.step j r x c c y
    simpa only [context,same] using step
  have exactOutput : jobs.flatMap output = BitTape.input w (rows (jobs.map Job.item)) := by
    clear ran
    induction jobs with
    | nil => rfl
    | cons j js ih =>
      have head := (fit j List.mem_cons_self).1
      have tail := ih (fun j h=>fit j (List.mem_cons_of_mem _ h))
      rw [List.flatMap_cons,tail]
      have step : rows ((j::js).map Job.item) = (record j.item).toList ++ rows (js.map Job.item) := by
        cases h : record j.item <;> simp [rows,h]
      rw [step]
      unfold output
      rw [head]
      simp [BitTape.input,BitTape.block,List.flatMap_append]
  rw [exactOutput] at ran
  exact ran

end NarrowBandTargetRowsCm

#print axioms NarrowBandTargetRowsCm.reached
