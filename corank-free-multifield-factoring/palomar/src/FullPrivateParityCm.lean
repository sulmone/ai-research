/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenPrivateParityCm
public import ReachedSignedEvaluatorCm

public section

/-! Preserve the complete exponent report with the original class row.
The sparse codes stay identical, and reconstruction can read the exact
signed input from the retained row itself. -/
noncomputable section
namespace FullPrivateParityCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast)
open BitYPrivate (factorsTree listTree)
open TenScreenPrivateParityCm (input result)

abbrev PrivateRow := TenScreenPrivateParityCm.Row
open BitYReconstruct (entryTree)
open LiteralPublicRational (Entry)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def augmented (r : PrivateRow) : PrivateRow := ⟨.pair r.original (factorsTree r.factors), r.factors⟩

private def pack : T :=
  .pair (.mk (.mk (.mk T.arg.fst T.arg.snd) T.arg.snd) (.literal (.bit true))) .nil

def block := (TreeIO.body pack).seq TenScreenPrivateParityCm.block

theorem preserve (r : PrivateRow) : (augmented r).original = T.pair r.original (factorsTree r.factors) := by rfl

theorem same_parity (r : PrivateRow) :
    TenScreenPrivateParityCm.publicRow (augmented r).factors =
      TenScreenPrivateParityCm.publicRow r.factors := by rfl

theorem physical (r : PrivateRow) (d : ℕ)
    (fits : ∀ e ∈ TenScreenPrivateParityCm.entries r.factors, e.1.code.size ≤ d) :
    ∃ work, block.Exec (TreeIO.state (input r) true) (TreeIO.state (result (augmented r)) true) work := by
  have call : Call pack (input r) (.pair (input (augmented r)) (.bit true)) 18 := by
    apply Call.body
    exact (((Within.arg.left.mk Within.arg.right).mk Within.arg.right).mk Within.literal).mono (by decide)
  exact ⟨_, (TreeIO.one call).seq (TenScreenPrivateParityCm.run (augmented r) d fits)⟩

def entries (r : PrivateRow) : List Entry := r.factors.map fun pe => (.prime pe.1, pe.2)

def room (r : PrivateRow) := (BitFlagScan.walk BitFlagScan.pair r.factors).bits + 1

private theorem factors : BitYFlag.Factors (fun r => result (augmented r)) room (fun r => r.factors) :=
  ⟨fun r => by unfold room; omega, _,
    (Fast.input (e := fun r => result (augmented r)) (w := room)).left.right,
      fun r => BitYPrivate.factors_repr r.factors⟩

private theorem packed : Fast (fun r => result (augmented r)) room (fun r => listTree entryTree (entries r)) := by
  have nums := BitYFlag.factors factors
  have key := (Fast.const (.tag 1)).pair nums.1.fast
  have id := BitYFlag.pairing (.const 1) nums.1
  have exponent := BitYMetadata.cast nums.2
  have data := BitYFlag.Block.map factors.seq (fun _ pe => entryTree (.prime pe.1, pe.2))
    (id.fast.pair (key.pair exponent.fast))
  have repr (xs : List Entry) : BitYProbeCount.packList (xs.map entryTree) = listTree entryTree xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change T.pair (entryTree x) (BitYProbeCount.packList (xs.map entryTree)) =
        T.pair (entryTree x) (listTree entryTree xs)
      rw [ih]
  apply data.fast.output_eq
  intro r
  rw [← repr (entries r)]
  simp only [entries, List.map_map, Function.comp_def]

theorem prepared : Fast (fun r => result (augmented r)) room
    (fun r => ReachedSignedEvaluatorCm.tree (.signed (entries r))) :=
  (Fast.const (.bit false)).pair ((Fast.const (.bit false)).pair packed)

@[expose] def extractor : T := .pair (.mk (BitYSeed.body prepared) (.literal (.bit true))) .nil

theorem signed (r : PrivateRow) :
    (TreeIO.body extractor).Exec (TreeIO.state (result (augmented r)) true)
      (TreeIO.state (ReachedSignedEvaluatorCm.tree (.signed (entries r))) true)
      (TreeIO.bill extractor (result (augmented r)) (ReachedSignedEvaluatorCm.tree (.signed (entries r))) true
        ((room r + 2) ^ BitYSeed.exp prepared + 2)) :=
  TreeIO.one (Call.body ((BitYSeed.priced prepared r _).mk Within.literal))

end FullPrivateParityCm

#print axioms FullPrivateParityCm.physical
#print axioms FullPrivateParityCm.signed
