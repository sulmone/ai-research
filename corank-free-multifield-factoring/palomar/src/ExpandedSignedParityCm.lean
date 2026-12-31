module

public import ExpandedSignedSplitCm
public import ExpandedLedgerSurveyCm
public import BitYReconstructEncounterNumbers
import all BitYReconstructEncounterNumbers

public section

/-! Convert the exact signed rational word to the positive solver
columns. Append the reached field flags before the common radix survey. -/
noncomputable section
namespace ExpandedSignedParityCm

open BitTape BitXCode BitYCost BitYFeasible
open FifthSignedSourceWord (RationalKey)
open LiteralPublicRational (Entry)
open Wave3GCRTParityLabels (Column rational code bareCode)
open BitYPrivate (listTree)
open PhysicalSignedPeelingCm (Row StampedAtom)
open ExpandedSignedSplitCm (rationalPart atomPart rationalTree)
open BitYReconstruct (entryTree keyTree)
open BitYReconstructEncounter (pairCode pair_run arith)

set_option maxRecDepth 29000
set_option maxHeartbeats 850000

@[expose] def rationalTerms (es : List Entry) : List (SparseParityRuns.Entry ℕ) :=
  es.map fun e => (code (rational e.1),(e.2 : ZMod 2))

@[expose] def atomTerms (flags : StampedAtom → List (SparseParityRuns.Entry Column))
    (es : List ExpandedSignedSplitCm.SignedAtom) : List (SparseParityRuns.Entry ℕ) :=
  es.flatMap fun e => (flags e.1).map fun f => (code f.1, f.2 * (e.2 : ZMod 2))

theorem atomTerms_positive (flags : StampedAtom → List (SparseParityRuns.Entry Column))
    (es : List ExpandedSignedSplitCm.SignedAtom) : ∀ e ∈ atomTerms flags es, 0 < e.1 := by
  intro e present
  obtain ⟨p, _, written⟩ := List.mem_flatMap.mp present
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp written
  exact Wave3GCRTParityLabels.code_positive f.1

private theorem rat_positive (es : List Entry) : ∀ e ∈ rationalTerms es, 0 < e.1 := by
  intro e present
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp present
  exact Wave3GCRTParityLabels.code_positive (rational r.1)

theorem rational_weight (es : List Entry) (k : RationalKey) :
    SparseParityRuns.weight id (code (rational k)) (rationalTerms es) =
      (PrintedPublicMatrixLayout.exponentVector es k : ZMod 2) := by
  simpa only [SparseParityRuns.weight, rationalTerms, List.map_map, Function.comp_def, id_eq] using
    Wave3GCRTParityLabels.rational_weight k es

private def labelWidth : RationalKey → ℕ
  | .sign => 1
  | .prime p => p.size
  | .denominator n => n.size

private def keyTag : T := T.arg.snd.fst.fst
private def keyData : T := T.arg.snd.fst.snd

private def rationalCode : T :=
  .branch keyTag (.literal (num (code .sign))) (.branch keyTag.snd
    (T.app succCode (pairCode (.literal (num 0)) keyData))
    (T.app succCode (pairCode (.literal (num 4)) keyData)))

def keyFee (k : RationalKey) := arith (labelWidth k + 1) + 15*(bareCode (rational k)).size + 54

private theorem positiveCode (e : Entry) (ctx : T) :
    Within rationalCode (.pair (entryTree e) ctx) (num (code (rational e.1))) (keyFee e.1) := by
  rcases e with ⟨k,z⟩
  cases k with
  | sign =>
    have tag : Within keyTag (.pair (entryTree (.sign,z)) ctx) .nil 5 := Within.arg.right.left.left
    exact (tag.no Within.literal).mono (by unfold keyFee; omega)
  | prime p =>
    let env := T.pair (entryTree (.prime p,z)) ctx
    have tag : Within keyTag env (.tag 1) 5 := Within.arg.right.left.left
    have data : Within keyData env (num p) 5 := Within.arg.right.left.right
    have paired := pair_run (W := p.size+1) (Within.literal (ρ := env) (y := num 0)) data
      (by simp) (by omega)
    have ready := BitYPre.succ_apply paired
    exact (tag.yes (tag.snd.no ready)).mono (by
      simp only [keyFee,labelWidth,Wave3GCRTParityLabels.rational,bareCode]
      omega)
  | denominator n =>
    let env := T.pair (entryTree (.denominator n,z)) ctx
    have tag : Within keyTag env (.tag 2) 5 := Within.arg.right.left.left
    have data : Within keyData env (num n) 5 := Within.arg.right.left.right
    have three : (4 : ℕ).size ≤ n.size+1+2 := by
      rw [show (4 : ℕ).size = 3 by decide]
      omega
    have paired := pair_run (W := n.size+1) (Within.literal (ρ := env) (y := num 4)) data
      three (by omega)
    have ready := BitYPre.succ_apply paired
    exact (tag.yes (tag.snd.yes ready)).mono (by
      simp only [keyFee,labelWidth,Wave3GCRTParityLabels.rational,bareCode]
      omega)

private def intRoom (e : Entry) := e.2.natAbs.size+1

private theorem signedInput : BitYMetadata.Signed entryTree intRoom Prod.snd :=
  ⟨Small.scale.mono (fun e => by unfold intRoom; omega),
    (Fast.input (e := entryTree) (w := intRoom)).right.right⟩

private theorem lowSigned : Fast entryTree intRoom (fun e => residue 2 (e.2 : ZMod 2)) :=
  (BitYFlag.intBit signedInput).fast

private def flagProgram : T :=
  .pair (rationalCode.mk (BitYSeed.body lowSigned)) .nil

def flagFee (e : Entry) := keyFee e.1 + (intRoom e+2)^BitYSeed.exp lowSigned+1

private theorem flag_call (e : Entry) :
    Call flagProgram (entryTree e) (BitYFlag.entry (code (rational e.1)) (e.2 : ZMod 2)) (flagFee e) := by
  exact Call.body ((positiveCode e flagProgram).mk (BitYSeed.priced lowSigned e flagProgram))

private def appendBody : T :=
  let rs := T.arg.fst
  let rest := T.arg.snd
  .branch rs rest
    (.mk (T.app (.literal flagProgram) rs.fst)
      (T.app .self (rs.snd.mk rest)))

def appendFee : List Entry → ℕ
  | [] => 8
  | x::xs => flagFee x+appendFee xs+28

private theorem packed_append (es : List Entry) (field : List (SparseParityRuns.Entry ℕ)) (ctx : T) :
    Within appendBody
      (TreeIO.frame appendBody (.pair (listTree entryTree es) (BitYFlag.pack id field)) ctx)
      (BitYFlag.pack id (rationalTerms es ++ field)) (appendFee es) := by
  induction es with
  | nil => exact (Within.arg.left.no Within.arg.right).mono (by simp [appendFee])
  | cons e es ih =>
    let env := TreeIO.frame appendBody
      (.pair (listTree entryTree (e::es)) (BitYFlag.pack id field)) ctx
    have input : Within .arg env (.pair (.pair (entryTree e) (listTree entryTree es)) (BitYFlag.pack id field)) 2 :=
      Within.arg
    have flag := (flag_call e).run Within.literal input.left.left
    have rest := Within.app Within.self (input.left.right.mk input.right) ih
    exact (input.left.yes (flag.mk rest)).mono (by simp only [appendFee]; omega)

@[expose] def frameInput (r : Row StampedAtom) (original : T) (retained : Bool)
    (field : List (SparseParityRuns.Entry ℕ)) : T :=
  .pair (.pair (.bit retained) original) (.pair (ExpandedSignedSplitCm.output r) (BitYFlag.pack id field))

def expanded (r : Row StampedAtom) (original : T) (retained : Bool)
    (field : List (SparseParityRuns.Entry ℕ)) (positive : ∀ e ∈ field, 0 < e.1) : ExpandedRelationParityCm.Row :=
  ⟨original,retained,rationalTerms (rationalPart r.entries) ++ field,
    fun e h => (List.mem_append.mp h).elim (rat_positive _ e) (positive e)⟩

private def frameBody : T :=
  let packed := T.app (.lam appendBody) (.mk T.arg.snd.fst.snd.fst T.arg.snd.snd)
  .mk (.mk T.arg.fst.fst (.mk T.arg.fst.snd packed)) (.literal (.bit true))

def program : T := .pair frameBody .nil
def block := TreeIO.body program

def fee (r : Row StampedAtom) := appendFee (rationalPart r.entries)+28

theorem counted (r : Row StampedAtom) (original : T) (retained : Bool)
    (field : List (SparseParityRuns.Entry ℕ)) (positive : ∀ e ∈ field, 0 < e.1) :
    Call program (frameInput r original retained field)
      (.pair (ExpandedRelationParityCm.input (expanded r original retained field positive)) (.bit true)) (fee r) := by
  apply Call.body
  let env := TreeIO.frame frameBody (frameInput r original retained field) .nil
  have e : Within .arg env (frameInput r original retained field) 2 := Within.arg
  have rat : Within T.arg.snd.fst.snd.fst env (rationalTree r.entries) 6 := e.right.left.right.left
  have words := Within.app Within.lam (rat.mk e.right.right) (packed_append (rationalPart r.entries) field env)
  exact ((e.left.left.mk (e.left.right.mk words)).mk Within.literal).mono (by unfold fee; omega)

theorem physical (r : Row StampedAtom) (original : T) (retained : Bool)
    (field : List (SparseParityRuns.Entry ℕ)) (positive : ∀ e ∈ field, 0 < e.1)
    (bound : ℕ) (fit : ∀ e ∈ (expanded r original retained field positive).terms, e.1.size ≤ bound) :
    let record : ExpandedLedgerSurveyCm.Record := ⟨expanded r original retained field positive, bound, fit⟩
    block.Exec (TreeIO.state (frameInput r original retained field) true)
      (TreeIO.state (ExpandedLedgerSurveyCm.frame record) true)
      (TreeIO.bill program (frameInput r original retained field) (ExpandedLedgerSurveyCm.frame record) true (fee r)) := by
  intro record
  exact TreeIO.one (counted r original retained field positive)

end ExpandedSignedParityCm

#print axioms ExpandedSignedParityCm.rational_weight
#print axioms ExpandedSignedParityCm.atomTerms_positive
#print axioms ExpandedSignedParityCm.physical
