/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeFieldFamilyCm
public import CofinalPostNarrowRecipeSlotsCm
public import MixedResidentFamilyCm
public import Batteries.Tactic.OpenPrivate
public import ReachedSignedEvaluatorCm
public import PrivateMixedRecoveryTailCm
import all PrivateMixedRecoveryTailCm
import all MixedFamilyRouteCm
import all ResidentAcceptedFamilyCm
import all CappedPrivateFirstBandCm
import all CompactSourceTemplateCm
import all LedgerSelectedRowsCm
import all ReachedSignedViewRowCm

public section

/-! Route the three physically emitted field families once. The recipe
loader and rational evaluator receive the same resulting family tree. -/
noncomputable section
namespace CofinalCRTResidentContextsCm

open BitTape BitXCode BitYCost
open TreeIO (tape state)
open ReachedSignedEvaluatorCm (metadata)
open private rationalAt from PrivateMixedRecoveryTailCm
open CofinalPrepareReceiptsCm (recoveryAt)
open CofinalWidePortsMountCm (Tape)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8800000

@[expose] def input (N budget k : ℕ) (a b c main wide narrow : T) : T :=
  .pair (num N) (.pair (num budget) (.pair (num k)
    (.pair a (.pair b (.pair c (MixedProbeBooksCm.input main wide narrow))))))

def family (a b c main wide narrow : T) :=
  MixedFamilyRouteCm.output a b c (MixedProbeBooksCm.merged main wide narrow)

private def numericSlot : T := .branch .arg (.literal .nil) ((T.app predCode .arg).mk (.literal .nil))
private def countBody : T := .app .outer numericSlot

def counts (f : T) : T := .pair countBody f.right.right.right.left

@[expose] def book (f : T) : T := f.right.right.right.right.left

def output (N budget k : ℕ) (f : T) : T :=
  .pair (.pair (ResidentRecipeQueueCm.context N f) (metadata budget N k f)) (.pair (counts f) (book f))

private def outputBody : T :=
  let raw := T.outer.fst
  let N := raw.fst
  let budget := raw.snd.fst
  let k := raw.snd.snd.fst
  let f := T.arg.fst
  let recipe := N.mk f
  let rational := budget.mk (N.mk (k.mk f))
  let count := (T.literal countBody).mk f.snd.snd.snd.fst
  let probes := f.snd.snd.snd.snd.fst
  ((recipe.mk rational).mk (count.mk probes)).mk (.literal (.bit false))

private def body : T :=
  let group := T.arg.snd.snd.snd
  let probes := (T.app (.literal MixedProbeBooksCm.program) group.snd.snd.snd).fst
  let request := group.fst.mk (group.snd.fst.mk (group.snd.snd.fst.mk probes))
  .app (.lam outputBody) (.app (.literal MixedFamilyRouteCm.program) request)

def program : T := .pair body .nil

def block := TreeIO.body program

theorem counted (N budget k : ℕ) (a b c main wide narrow : T) :
    Call program (input N budget k a b c main wide narrow)
      (.pair (output N budget k (family a b c main wide narrow)) (.bit false)) 350 := by
  apply Call.body
  let x := input N budget k a b c main wide narrow
  let env := TreeIO.frame body x .nil
  let f := family a b c main wide narrow
  have source : Within .arg env x 2 := .arg
  have group := source.right.right.right
  have probes := (MixedProbeBooksCm.counted main wide narrow).run Within.literal group.right.right.right
  have route := (MixedFamilyRouteCm.counted a b c (MixedProbeBooksCm.merged main wide narrow)).run
    Within.literal (group.left.mk (group.right.left.mk (group.right.right.left.mk probes.left)))
  let inner := TreeIO.frame outputBody (.pair f (.bit true)) env
  have old : Within .outer inner env 3 := Within.outer
  have args : Within .arg inner (.pair f (.bit true)) 2 := .arg
  have Nnum := old.left.left
  have budgetNum := old.left.right.left
  have countNum := old.left.right.right.left
  have familyTree := args.left
  have recTree := Nnum.mk familyTree
  have rat := budgetNum.mk (Nnum.mk (countNum.mk familyTree))
  have count := (Within.literal (y:=countBody)).mk familyTree.right.right.right.left
  have probesOut := familyTree.right.right.right.right.left
  have out := ((recTree.mk rat).mk (count.mk probesOut)).mk (Within.literal (y:=T.bit false))
  exact (Within.app Within.lam route out).mono (by decide)

theorem reached (N budget k : ℕ) (a b c main wide narrow : T) :
    let i := input N budget k a b c main wide narrow
    let o := output N budget k (family a b c main wide narrow)
    block.Exec (state i true) (state o false) (TreeIO.bill program i o false 350) :=
  TreeIO.one (counted N budget k a b c main wide narrow)

def rationalHeader : Tape :=
  let header : PrivateMixedRationalTailCm.Tape := .inl (.inr (.inr (.inr true)))
  recoveryAt (.inr (.inr (.inl (rationalAt header))))

theorem rational_frame (N budget k : ℕ) (f : T) :
    Cell.bit false::tape (output N budget k f).left.right=ReachedSignedEvaluatorCm.header budget N k f := by rfl

theorem recipe_frame (N budget k : ℕ) (f : T) :
    (output N budget k f).left.left=ResidentRecipeQueueCm.context N f := by rfl

end CofinalCRTResidentContextsCm

#print axioms CofinalCRTResidentContextsCm.reached
