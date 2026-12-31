/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTParityLabels
public import MaterializedRecordEncoder

public section

noncomputable section

namespace Wave3GCRTParityRow

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitYFlag (Factors)
open BandArchiveRationalParityCm (Archive)
open SparseParityRuns (Entry)
open Wave3GCRTParityLabels
local notation "columnCode" => Wave3GCRTParityLabels.code
open FifthSignedSourceWord (RationalKey)

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

structure Request where
  archive : Archive
  other : List (Entry Column)

@[expose] noncomputable def input (r : Request) : T :=
  .pair r.archive.tree (BitYFlag.pack columnCode r.other)

@[expose] noncomputable def room (r : Request) : ℕ :=
  (BitFlagScan.walk BitFlagScan.pair r.archive.rational.factors).bits +
    r.archive.field.size + r.other.length + (r.other.map (fun p=>(columnCode p.1).size)).sum + 1

@[expose] def entries (r : Request) : List (Entry Column) := reportEntries r.archive ++ r.other

@[expose] noncomputable def flags (r : Request) := SparseParityRuns.flags columnCode (entries r)

@[expose] noncomputable def codes (r : Request) := (flags r).map columnCode

private theorem archiveFast : Fast input room (fun r=>r.archive.tree) :=
  (Fast.input (e:=input) (w:=room)).left

private theorem factorsFast : Factors input room (fun r=>r.archive.rational.factors) := by
  refine ⟨fun r=>?_,_,archiveFast.right.left,fun r=>BitYPrivate.factors_repr r.archive.rational.factors⟩
  unfold room
  omega

private theorem fieldFast : Num input room (fun r=>r.archive.field) :=
  ⟨Small.scale.mono (fun r=>by unfold room; omega),archiveFast.left.left⟩

private theorem reportPacked : BitYFlag.Block input room
    (fun r=>(reportEntries r.archive).map (fun pe=>BitYFlag.entry (columnCode pe.1) pe.2)) := by
  have numbers := BitYFlag.factors factorsFast
  have primes := BitYFlag.Block.map factorsFast.seq
    (fun _ f=>BitYFlag.entry (columnCode (.prime f.1)) (f.2:ZMod 2))
    (BitYFlag.item ((BitYFlag.pairing (.const 0) numbers.1).add (.const 1)) (BitYFlag.castBit numbers.2))
  have denominator := BitYFlag.item ((BitYFlag.pairing (.const 4) fieldFast).add (.const 1)) BitYFlag.one
  have sign : Fast input room (fun _=>BitYFlag.entry (columnCode .sign) 1) :=
    BitYFlag.item (.const (columnCode .sign)) BitYFlag.one
  have primeView : BitYFlag.Block input room
      (fun r=>(r.archive.rational.factors.map (fun (p,e)=>(Column.prime p,(e:ZMod 2)))).map
        (fun pe=>BitYFlag.entry (columnCode pe.1) pe.2)) :=
    primes.eq (fun _=>by simp only [List.map_map,Function.comp_def])
  exact BitYFlag.Block.cons sign (BitYFlag.Block.cons denominator primeView)

private theorem otherPacked : BitYFlag.Block input room
    (fun r=>r.other.map (fun pe=>BitYFlag.entry (columnCode pe.1) pe.2)) := by
  have len : Small room (fun r : Request=>r.other.length) :=
    Small.scale.mono (fun r=>by unfold room; omega)
  exact ⟨len.mono (fun r=>by simp),(Fast.input (e:=input) (w:=room)).right⟩

private theorem packed : Fast input room (fun r=>BitYFlag.pack columnCode (entries r)) := by
  simpa only [entries,BitYFlag.pack,List.map_append] using (reportPacked.append otherPacked).fast

theorem sorted (r : Request) : (codes r).Pairwise (·<·) :=
  (BitYFlag.sorted columnCode (entries r)).map _ (fun _ _ h=>h)

theorem code_mem (r : Request) (c : Column) :
    columnCode c∈codes r ↔ SparseParityRuns.weight columnCode c (entries r)≠0 := by
  rw [codes,List.mem_map,←SparseParityRuns.mem_flags columnCode code_injective (entries r)]
  change (∃ c'∈flags r, columnCode c'=columnCode c) ↔ c∈flags r
  exact ⟨fun ⟨_,mem,eq⟩=>(code_injective eq) ▸ mem,fun mem=>⟨c,mem,rfl⟩⟩

theorem rational_code_mem (r : Request) (k : RationalKey)
    (only : ∀ e∈r.other,isAlgebraic e.1) :
    columnCode (rational k)∈codes r ↔
      (PrintedPublicMatrixLayout.exponentVector (Wave3GCRTArchiveCorrection.entries r.archive) k:ZMod 2)≠0 := by
  rw [code_mem,entries,report_weight _ _ only]

noncomputable def treeProgram : T :=
  .app (.lam BitYFlag.reduceBody) (BitYSeed.body packed)

def visits (r : Request) (width : ℕ) :=
  (room r+2)^BitYSeed.exp packed + BitYFlag.reduceCost (entries r).length width+2

private theorem data_eq (xs : List Column) :
    BitYSparseMount.data columnCode xs=BitYPrivate.listTree num (xs.map columnCode) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change T.pair (num (columnCode a)) (BitYSparseMount.data columnCode l)=
      T.pair (num (columnCode a)) (BitYPrivate.listTree num (l.map columnCode))
    rw [ih]

theorem counted (r : Request) (width : ℕ)
    (bounded : ∀ pe∈entries r,(columnCode pe.1).size≤width) (ctx : T) :
    Within treeProgram (.pair (input r) ctx) (BitYPrivate.listTree num (codes r)) (visits r width) := by
  have encoded := BitYSeed.priced packed r ctx
  have reduced := BitYFlag.reduce_run columnCode code_injective (entries r) bounded (.pair (input r) ctx)
  rw [data_eq] at reduced
  exact (Within.app Within.lam encoded reduced).mono (show _≤visits r width by unfold visits; omega)

noncomputable def producer : T := .pair (.mk treeProgram (.literal (.bit false))) .nil

noncomputable def block := TreeIO.body producer

noncomputable def price (r : Request) (width : ℕ) :=
  TreeIO.bill producer (input r) (BitYPrivate.listTree num (codes r)) false (visits r width+2)

/-- Read the archive report and field stamp to emit a corrected sorted
row with no further fair draws. -/
theorem physical (r : Request) (width : ℕ)
    (bounded : ∀ pe∈entries r,(columnCode pe.1).size≤width) :
    block.Exec (TreeIO.state (input r) true)
      (TreeIO.state (BitYPrivate.listTree num (codes r)) false) (price r width) :=
  TreeIO.one (Call.body (((counted r width bounded _).mk Within.literal).mono (by omega)))

end Wave3GCRTParityRow

#print axioms Wave3GCRTParityRow.rational_code_mem
#print axioms Wave3GCRTParityRow.physical
