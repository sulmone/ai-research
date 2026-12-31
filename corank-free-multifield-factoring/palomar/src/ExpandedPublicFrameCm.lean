/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedLedgerSurveyCm
public import CorrectedPrivateSurveyCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedPrivateSurveyCm

public section

/-! Read a reached corrected public relation and encode the same
canonical nonprivate columns in the expanded ledger frame format. -/
noncomputable section
namespace ExpandedPublicFrameCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (width state)
open CorrectedPrivateSurveyCm (Public)
open BitYPrivate (listTree)
open private codes_positive from CorrectedPrivateSurveyCm

set_option maxRecDepth 29000
set_option maxHeartbeats 3300000

@[expose] def raw (r : Public) := CorrectedPrivateSurveyCm.input (.inr r)
@[expose] def columns (r : Public) := CorrectedPrivateSurveyCm.publicCodes r

@[expose] def terms (r : Public) : List (SparseParityRuns.Entry ℕ) := (columns r).map (fun p=>(p,1))

def expanded (r : Public) : ExpandedRelationParityCm.Row :=
  ⟨raw r,false,terms r,fun _ h => by
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp h
    exact codes_positive r mem⟩

def record (r : Public) (bound : ℕ) (fits : ∀ k∈columns r, k.size≤bound) : ExpandedLedgerSurveyCm.Record :=
  ⟨expanded r,bound,fun _ h => by obtain ⟨c,mem,rfl⟩ := List.mem_map.mp h; exact fits c mem⟩

private def listBody : T :=
  let entry := T.arg.fst.mk (.literal ((BitYFlag.entry 0 1).right))
  .branch .arg (.literal .nil) (entry.mk (T.app .self T.arg.snd))

private theorem entries (xs : List ℕ) (cap : T) :
    Within listBody (TreeIO.frame listBody (listTree num xs) cap)
      (BitYFlag.pack id (xs.map (fun p=>(p,(1:ZMod 2))))) (20*xs.length+6) := by
  induction xs with
  | nil => exact (Within.arg.no Within.literal).mono (by decide)
  | cons p ps ih =>
    let env := TreeIO.frame listBody (listTree num (p::ps)) cap
    have x : Within .arg env (.pair (num p) (listTree num ps)) 2 := .arg
    have tail := Within.app Within.self x.right ih
    have entry := x.left.mk (Within.literal (y:=(BitYFlag.entry 0 1).right))
    have same : BitYFlag.pack id ((p::ps).map (fun q=>(q,(1:ZMod 2)))) =
        .pair (.pair (num p) (BitYFlag.entry 0 1).right)
          (BitYFlag.pack id (ps.map (fun q=>(q,(1:ZMod 2))))) := by
      simp only [BitYFlag.pack,List.map_cons,BitYProbeCount.packList,List.foldr_cons,BitYFlag.entry,id_eq,T.right]
    rw [same]
    exact (x.yes (a:=.literal .nil) (entry.mk tail)).mono (show _ ≤ 20*(p::ps).length+6 by
      simp only [List.length_cons]
      omega)

private def body : T :=
  let cols := T.app (.literal CorrectedPrivateSurveyCm.program) ((T.literal .nil).mk .arg)
  let es := T.app (.lam listBody) cols
  let framed := (T.literal (.bit false)).mk (T.arg.mk es)
  framed.mk (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program

@[expose] def fee (r : Public) := CorrectedPrivateSurveyCm.cost (.inr r) + 20*(columns r).length+30

theorem counted (r : Public) :
    Call program (raw r) (.pair (ExpandedRelationParityCm.input (expanded r)) (.bit true)) (fee r) := by
  apply Call.body
  let env := TreeIO.frame body (raw r) .nil
  have x : Within .arg env (raw r) 2 := .arg
  have cols := (CorrectedPrivateSurveyCm.projects (.inr r)).run Within.literal (Within.literal.mk x)
  have terms := Within.app Within.lam cols (entries (columns r) env)
  exact ((Within.literal.mk (x.mk terms)).mk Within.literal).mono (by unfold fee; omega)

theorem exec (r : Public) :
    block.Exec (state (raw r) true) (state (ExpandedRelationParityCm.input (expanded r)) true)
      (TreeIO.bill program (raw r) (ExpandedRelationParityCm.input (expanded r)) true (fee r)) :=
  TreeIO.one (counted r)

private theorem weight_unit (xs : List ℕ) (unique : xs.Nodup) (k : ℕ) :
     SparseParityRuns.weight id k (xs.map (fun x=>(x,(1:ZMod 2)))) =
       if k∈xs then 1 else 0 := by
  induction xs with
  | nil => simp [SparseParityRuns.weight]
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp unique
    have step : SparseParityRuns.weight id k ((x::xs).map (fun p=>(p,(1:ZMod 2)))) =
        (if x=k then 1 else 0) + SparseParityRuns.weight id k (xs.map (fun p=>(p,(1:ZMod 2)))) := rfl
    rw [step, ih tail]
    by_cases same : x=k
    · subst x
      simp [no]
    · have other := Ne.symm same
      simp [same,other]

theorem same_columns (r : Public) : ExpandedRelationParityCm.codes (expanded r) = columns r := by
  have inputSorted : (columns r).Pairwise (· < ·) :=
    CorrectedPrivateSurveyCm.sortedRows [.inr r] _ (by simp [columns,CorrectedPrivateSurveyCm.rows,CorrectedPrivateSurveyCm.row])
  have inputDistinct : (columns r).Nodup := inputSorted.imp Nat.ne_of_lt
  have outputSorted := ExpandedRelationParityCm.sorted (expanded r)
  have outputDistinct := outputSorted.imp Nat.ne_of_lt
  have same (k : ℕ) : k ∈ ExpandedRelationParityCm.codes (expanded r) ↔ k ∈ columns r := by
    change k∈SparseParityRuns.flags id (terms r) ↔ _
    rw [SparseParityRuns.mem_flags id Function.injective_id, terms, weight_unit _ inputDistinct]
    by_cases yes : k∈columns r <;> simp [yes]
  apply List.Perm.eq_of_pairwise' (r:=(·≤·)) (outputSorted.imp Nat.le_of_lt) (inputSorted.imp Nat.le_of_lt)
  exact (List.perm_ext_iff_of_nodup outputDistinct inputDistinct).mpr same

end ExpandedPublicFrameCm

#print axioms ExpandedPublicFrameCm.exec
#print axioms ExpandedPublicFrameCm.same_columns
