/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedAtomMultiplicityCm
public import ExpandedSignedFieldPacketCm
public import BitYReconstructWordSupport
import all BitYReconstructWordSupport

public section

/-! Compile the exact physical signed atom frame to copies of the
same stamped occurrence with the reached denominator flag. -/
noncomputable section
namespace SignedFieldOccurrenceExpandCm

open BitTape BitXCode BitYCost
open BitYPrivate (listTree)
open PhysicalSignedPeelingCm (atomTree)
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open ExpandedSignedFieldPacketCm (Occurrence copies)
open BitYReconstruct (copiesCode copies_counted)

set_option maxHeartbeats 650000
set_option maxRecDepth 26000

@[expose] def tree (o : Occurrence) := T.pair (atomTree o.1) (.bit o.2)

@[expose] def output (e : SignedAtom) := listTree tree (copies e)

private def rep : T := copiesCode T.arg.snd.fst (T.arg.fst.mk T.arg.snd.snd)

private def body : T := .mk rep (.literal (.bit true))

def program : T := .pair body .nil
def repeatBlock := TreeIO.body program

@[expose] def steps (n : ℕ) := n*(15*n.size+22)+30

theorem repeated (e : SignedAtom) :
    Call program (SignedAtomMultiplicityCm.output (atomTree e.1) e.2)
      (.pair (output e) (.bit true)) (steps e.2.natAbs) := by
  apply Call.body
  let rho := TreeIO.frame body (SignedAtomMultiplicityCm.output (atomTree e.1) e.2) .nil
  have arg : Within T.arg rho (SignedAtomMultiplicityCm.output (atomTree e.1) e.2) 2 := Within.arg
  have count : Within T.arg.snd.fst rho (num e.2.natAbs) 4 := arg.right.left
  have stamp : Within (T.arg.fst.mk T.arg.snd.snd) rho (tree (e.1, decide (e.2 < 0))) 8 :=
    arg.left.mk arg.right.right
  have list := copies_counted tree (e.1, decide (e.2 < 0)) (B := e.2.natAbs.size) count stamp le_rfl
  have pair := list.mk (Within.literal (y := .bit true))
  exact pair.mono (by unfold steps; omega)

def block := (TreeIO.body SignedAtomMultiplicityCm.program).seq repeatBlock

def price (e : SignedAtom) :=
  let input := signedAtomTree e
  let tagged := SignedAtomMultiplicityCm.output (atomTree e.1) e.2
  TreeIO.bill SignedAtomMultiplicityCm.program input tagged true (SignedAtomMultiplicityCm.visits e.2) + 1 +
    TreeIO.bill program tagged (output e) true (steps e.2.natAbs)

theorem physical (e : SignedAtom) :
    block.Exec (TreeIO.state (signedAtomTree e) true) (TreeIO.state (output e) true) (price e) := by
  exact (SignedAtomMultiplicityCm.physical (atomTree e.1) e.2).seq (TreeIO.one (repeated e))

end SignedFieldOccurrenceExpandCm

#print axioms SignedFieldOccurrenceExpandCm.physical
