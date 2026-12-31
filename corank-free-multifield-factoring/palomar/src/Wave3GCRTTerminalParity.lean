/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTParityLabels
public import BitTapePrivateLog
import all BitTapePrivateLog

public section

noncomputable section

namespace Wave3GCRTTerminalParity

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open MainInternalRequestLoop (Word Atom)
open SparseParityRuns (Entry)
open BitTape.Private.Log (wordTree word_repr)
open Wave3GCRTParityLabels
local notation "columnCode" => Wave3GCRTParityLabels.code
local notation "keyColumn" => Wave3GCRTParityLabels.rational
open FifthSignedSourceWord (RationalKey StampedWord correction)
open PrintedPublicMatrixLayout (exponentVector)
open BitYFlag (Atoms)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

@[expose] def primeEntries (word : Word) : List (Entry Column) :=
  word.flatMap (fun atom=>atom.rational.map (fun (p,e)=>(.prime p,(e:ZMod 2))))

@[expose] def wordBit (word : Word) : ZMod 2 := (word.map (fun _=>1)).sum

/-- Aggregate the sign and field-denominator columns once per word.
The occurrence comes from the same stamp used by the signed itinerary. -/
@[expose] def report (occurrence : ℕ) (word : Word) : List (Entry Column) :=
  (.sign,wordBit word)::(.denominator occurrence,wordBit word)::primeEntries word

@[expose] def signedEntries (occurrence : ℕ) (word : Word) : List (RationalKey×ℤ) :=
  (word.map (correction occurrence)).flatten

theorem stamped_entries {n : ℕ} (s : StampedWord n) :
    signedEntries s.fieldOccurrence s.word=FifthRationalLedger.correctionEntries s := by rfl

theorem wordBit_count (word : Word) : wordBit word=(word.length:ZMod 2) := by
  induction word with
  | nil => simp [wordBit]
  | cons atom tail ih =>
    simp only [wordBit,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    change 1+wordBit tail=(tail.length:ZMod 2)+1
    rw [ih,add_comm]

private theorem cast_atom (occurrence : ℕ) (a : Atom) :
    (correction occurrence a).map (fun (k,e)=>(keyColumn k,(e:ZMod 2))) =
      (.sign,1)::(.denominator occurrence,1)::primeEntries [a] := by
  simp only [primeEntries,correction,List.map_cons,List.map_map,Wave3GCRTParityLabels.rational,Int.cast_one,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  congr 2
  apply List.map_congr_left
  rintro ⟨p,e⟩ _
  simp

theorem report_weight (occurrence : ℕ) (word : Word) (k : Column) :
    SparseParityRuns.weight columnCode k (report occurrence word) =
      SparseParityRuns.weight columnCode k
        ((signedEntries occurrence word).map (fun (tag,e)=>(keyColumn tag,(e:ZMod 2)))) := by
  induction word with
  | nil => simp [report,wordBit,primeEntries,signedEntries,SparseParityRuns.weight]
  | cons atom tail ih =>
    simp only [signedEntries,List.map_cons,List.flatten_cons,List.map_append,weight_append,cast_atom]
    simp only [signedEntries] at ih
    rw [←ih]
    simp only [report,wordBit,primeEntries,List.map_cons,List.sum_cons,List.flatMap_cons]
    simp only [SparseParityRuns.weight,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      List.flatMap_nil,List.append_nil]
    by_cases s : columnCode Column.sign=columnCode k <;>
      by_cases d : columnCode (Column.denominator occurrence)=columnCode k <;>
        simp only [s,d,ite_true,ite_false] <;> abel

theorem rational_weight_exact (occurrence : ℕ) (word : Word) (k : RationalKey) :
    SparseParityRuns.weight columnCode (keyColumn k) (report occurrence word) =
      (exponentVector (signedEntries occurrence word) k:ZMod 2) :=
  (report_weight occurrence word (keyColumn k)).trans (rational_weight k _)

structure Request where
  occurrence : ℕ
  word : Word
  other : List (Entry Column)

@[expose] def input (r : Request) : T :=
  .pair (.pair (num r.occurrence) (wordTree r.word)) (BitYFlag.pack columnCode r.other)

@[expose] def room (r : Request) : ℕ :=
  (BitFlagScan.walk BitFlagScan.atom r.word).bits+r.occurrence.size+
    r.other.length+(r.other.map (fun e=>(columnCode e.1).size)).sum+1

@[expose] def entries (r : Request) : List (Entry Column) := report r.occurrence r.word++r.other

@[expose] def flags (r : Request) := SparseParityRuns.flags columnCode (entries r)

@[expose] def codes (r : Request) := (flags r).map columnCode

private theorem atoms : Atoms input room Request.word := by
  refine ⟨fun r=>?_,_,(Fast.input (e:=input) (w:=room)).left.right,fun r=>word_repr r.word⟩
  unfold room
  omega

private theorem occurrenceFast : Num input room Request.occurrence :=
  ⟨Small.scale.mono (fun r=>by unfold room; omega),
    (Fast.input (e:=input) (w:=room)).left.left⟩

private theorem primePacked :
    BitYFlag.Block input room
      (fun r=>(primeEntries r.word).map (fun pe=>BitYFlag.entry (columnCode pe.1) pe.2)) := by
  have fs := BitYFlag.rational atoms
  have numbers := BitYFlag.factors fs
  have tags := (BitYFlag.pairing (.const 0) numbers.1).add (.const 1)
  have items := BitYFlag.item tags (BitYFlag.castBit numbers.2)
  have each := BitYFlag.Block.map fs.seq
    (fun _ f=>BitYFlag.entry (columnCode (.prime f.1)) (f.2:ZMod 2)) items
  refine (BitYFlag.Block.flat atoms.seq
    (fun _ a=>a.rational.map (fun f=>BitYFlag.entry (columnCode (.prime f.1)) (f.2:ZMod 2))) each).eq ?_
  intro r
  unfold primeEntries
  generalize r.word=word
  induction word with
  | nil => rfl
  | cons a rest ih =>
    simpa only [List.map_cons,List.flatten_cons,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def] using
      congrArg (fun tail=>_++tail) ih

private theorem reportPacked :
    BitYFlag.Block input room
      (fun r=>(report r.occurrence r.word).map (fun pe=>BitYFlag.entry (columnCode pe.1) pe.2)) := by
  have count : BitYFlag.Bit input room (fun r=>wordBit r.word) :=
    BitYFlag.sum atoms.seq (fun _ _=>1) BitYFlag.one
  have sign := BitYFlag.item (.const (columnCode .sign)) count
  have denom := BitYFlag.item ((BitYFlag.pairing (.const 4) occurrenceFast).add (.const 1)) count
  exact BitYFlag.Block.cons sign (BitYFlag.Block.cons denom primePacked)

private theorem otherPacked : BitYFlag.Block input room
    (fun r=>r.other.map (fun pe=>BitYFlag.entry (columnCode pe.1) pe.2)) := by
  refine ⟨Small.scale.mono (fun r=>?_),(Fast.input (e:=input) (w:=room)).right⟩
  simp only [List.length_map,room]
  omega

private theorem packed : Fast input room (fun r=>BitYFlag.pack columnCode (entries r)) := by
  simpa only [entries,BitYFlag.pack,List.map_append] using (reportPacked.append otherPacked).fast

def body := T.app (.lam BitYFlag.reduceBody) (BitYSeed.body packed)

def program := T.pair (T.mk body (.literal (.bit false))) .nil

def block := TreeIO.body program

def visits (r : Request) (width : ℕ) :=
  (room r+2)^BitYSeed.exp packed+BitYFlag.reduceCost (entries r).length width+8

theorem counted (r : Request) (width : ℕ)
    (bounded : ∀ pe∈entries r,(columnCode pe.1).size≤width) (ctx : T) :
    Within body (.pair (input r) ctx) (BitYSparseMount.data columnCode (flags r)) (visits r width) := by
  have all := BitYSeed.priced packed r ctx
  have reduce := BitYFlag.reduce_run columnCode code_injective (entries r) bounded (.pair (input r) ctx)
  exact (Within.app Within.lam all reduce).mono (show _≤visits r width by unfold visits; omega)

theorem exec (r : Request) (width : ℕ) (bounded : ∀ pe∈entries r,(columnCode pe.1).size≤width) :
    block.Exec (TreeIO.state (input r) true)
      (TreeIO.state (BitYSparseMount.data columnCode (flags r)) false)
      (TreeIO.bill program (input r) (BitYSparseMount.data columnCode (flags r)) false (visits r width)) := by
  apply TreeIO.one
  apply Call.body
  let ctx := TreeIO.frame (.mk body (.literal (.bit false))) (input r) .nil
  have all := BitYSeed.priced packed r ctx.right
  have reduce := BitYFlag.reduce_run columnCode code_injective (entries r) bounded ctx
  exact ((Within.app Within.lam all reduce).mk Within.literal).mono (by unfold visits; omega)

end Wave3GCRTTerminalParity

#print axioms Wave3GCRTTerminalParity.rational_weight_exact
#print axioms Wave3GCRTTerminalParity.exec
