/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedSignedFieldPacketCm
public import BitYReconstructProposal
public import BitYReconstructArchivePaid
import all BitYReconstructProposal
import all BitYReconstructArchivePaid

public section

/-! Read an actual resident probe field at its canonical tag. Emit
the canonical numeric ID and the exact monic-order recovery recipe. -/
noncomputable section
namespace ResidentFieldRecipeCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (Family FieldSlot slotID)
open BitYFamily (slot)
open LiteralPhysicalFieldData (low)
open BitYReconstruct (proposalTree proposalFee proposalInit)
open BitYReconstructArchive (slotCode)
open scoped Polynomial

set_option maxHeartbeats 1350000
set_option maxRecDepth 29000

variable {N k K : ℕ} {F : Family N k} {j : FieldSlot k}

@[expose] def input (N : ℕ) (f : T) (j : FieldSlot k) :=
  T.pair (num N) (.pair f (slot j))

@[expose] def recipe (F : Family N k) (j : FieldSlot k) : SelectedSignedFieldPacketCm.Recipe N :=
  let P := F.proposal j
  ⟨slotID j, low P, P.A, (P.A : ZMod N)*P.m,
    by rw [LiteralPhysicalFieldData.width]; omega⟩

@[expose] def output (F : Family N k) (j : FieldSlot k) :=
  T.pair (num (slotID j)) (proposalTree (F.proposal j))

private def body : T :=
  let f := T.arg.snd.fst
  let s := T.arg.snd.snd
  let ID := (T.lam slotCode).app s
  let data := T.arg.fst.mk ((f.fst.app s).mk (f.snd.fst.app s))
  (ID.mk ((T.lam proposalInit).app data)).mk (.literal (.bit true))

def program : T := .pair body .nil

@[expose] def visits (F : Family N k) (j : FieldSlot k) (K : ℕ) :=
  2*K + proposalFee N (F.level j) K + 15*k.size + 100

theorem counted {f : T} (big : 1 < N) (s : BitYFlag.Slot F j f K) :
    Call program (input N f j) (.pair (output F j) (.bit true)) (visits F j K) := by
  apply Call.body
  let env := TreeIO.frame body (input N f j) .nil
  have cell : Within T.arg env (input N f j) 2 := Within.arg
  have tag : Within T.arg.snd.snd env (slot j) 4 := cell.right.right
  have family : Within T.arg.snd.fst env f 4 := cell.right.left
  have level := s.level.run family.fst tag
  have proposal := s.proposal.run family.snd.fst tag
  have proposed := Within.app Within.lam (cell.left.mk (level.mk proposal))
    (BitYReconstruct.proposal_counted big s (.pair proposalInit env))
  have numeric := BitYReconstructArchive.slot_run tag
  exact ((numeric.mk proposed).mk Within.literal).mono (by unfold visits; omega)

def block := TreeIO.body program

theorem exec {f : T} (big : 1 < N) (s : BitYFlag.Slot F j f K) :
    block.Exec (TreeIO.state (input N f j) true) (TreeIO.state (output F j) true)
      (TreeIO.bill program (input N f j) (output F j) true (visits F j K)) :=
  TreeIO.one (counted big s)

theorem modulus (F : Family N k) (j : FieldSlot k) :
    LiteralPublicOrder.modulus (recipe F j).modulus = (F.proposal j).g :=
  LiteralPhysicalFieldData.modulus_eq _

@[expose] def units_link (F : Family N k) (j : FieldSlot k) (rows : List SelectedExpandedFieldCm.SignedRow)
    (reply : BitTape.Pick.Answer) (lead : (ZMod N)ˣ)
    (value : (lead : ZMod N) = ((F.proposal j).A : ZMod N)) :
    ExpandedSignedFieldPacketCm.Link ((recipe F j).packet rows reply) (F.proposal j).m
      (SelectedExpandedFieldCm.selected rows (slotID j) reply) :=
  (recipe F j).link rows reply (F.proposal j).m lead value rfl

end ResidentFieldRecipeCm

#print axioms ResidentFieldRecipeCm.exec
