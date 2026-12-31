/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectContextWireCm
public import PairedPrivateOrdinalMountCm
public import MixedProbeBooksCm

public section

/-! The wide occurrence is the first auxiliary slot. Its starting
ordinal reserves the numbered private and narrow pair intervals. -/
noncomputable section
namespace WideDirectStampCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot slotID)
open WideAuxJobInputCm (origin)
open TreeIO (state width)

set_option maxRecDepth 26500
set_option maxHeartbeats 3900000

@[expose] def wideSlot (m : ℕ) : FieldSlot (m+2) := some ⟨0,by omega⟩

theorem canonical (m : ℕ) : slotID (wideSlot m)=1 := by rfl

theorem book_slot {m : ℕ} (main wide first : T) (tail : Fin m→T) :
    MixedProbeBooksCm.order main wide first tail (wideSlot m)=wide := by rfl

@[expose] def input (N lo hi : ℕ) (ctx : T) (privateCount narrowTop : ℕ) :=
  T.pair (CappedPrivateDescendantWalkCm.context N lo hi ctx privateCount) (num narrowTop)

@[expose] def stamps (privateCount narrowTop : ℕ) : T := .pair (num 1) (num (origin privateCount narrowTop))

private def body : T :=
  let count := T.arg.fst.snd.fst.fst
  let top := T.arg.snd
  let twice := T.app (.app addCode top) top
  let ordinal := T.app (.app addCode count) twice
  ((T.literal (num 1)).mk ordinal).mk (.literal (.bit true))

def program := T.pair body .nil
def block := TreeIO.body program
@[expose] def fee (privateCount narrowTop : ℕ) := 20*privateCount.size+180*narrowTop.size+250

theorem counted (N lo hi : ℕ) (ctx : T) (privateCount narrowTop : ℕ) :
    Call program (input N lo hi ctx privateCount narrowTop)
      (.pair (stamps privateCount narrowTop) (.bit true)) (fee privateCount narrowTop) := by
  apply Call.body
  let e := TreeIO.frame body (input N lo hi ctx privateCount narrowTop) .nil
  have raw : Within .arg e (input N lo hi ctx privateCount narrowTop) 2 := .arg
  have twice := BitYPre.add_apply raw.right raw.right
  have left := BitYPre.add_apply raw.left.right.left.left twice
  have doubled : (narrowTop+narrowTop).size≤narrowTop.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have prior := Nat.lt_size_self narrowTop
    omega
  have exactOrd : privateCount + (narrowTop+narrowTop)=origin privateCount narrowTop := by unfold origin; omega
  rw [exactOrd] at left
  exact ((Within.literal.mk left).mk Within.literal).mono (by unfold fee; omega)

theorem reached (N lo hi : ℕ) (ctx : T) (privateCount narrowTop : ℕ) :
    block.Exec (state (input N lo hi ctx privateCount narrowTop) true)
      (state (stamps privateCount narrowTop) true)
      (TreeIO.bill program (input N lo hi ctx privateCount narrowTop)
        (stamps privateCount narrowTop) true (fee privateCount narrowTop)) :=
  TreeIO.one (counted N lo hi ctx privateCount narrowTop)

theorem for_queue (x : WideReachedContextCodecCm.Input) (privateCount narrowTop : ℕ)
    (field : x.row.occurrence=1) (ordinal : x.row.ordinal=origin privateCount narrowTop) :
    WideReachedResidentRowCm.stamps x.row=stamps privateCount narrowTop := by
  simp only [WideReachedResidentRowCm.stamps,stamps,field,ordinal]

theorem private_below {i privateCount narrowTop j : ℕ} (below : i<privateCount) :
    i<origin privateCount narrowTop+j := by unfold origin; omega

theorem narrow_below {i privateCount narrowTop j : ℕ} (narrow : i<2*narrowTop) :
    privateCount+i<origin privateCount narrowTop+j := by unfold origin; omega

def fromPrivateProgram : T :=
  .pair (.app (.literal program) (T.arg.mk T.arg.fst)) .nil

theorem counted_from_private (N lo hi : ℕ) (ctx : T) (privateCount : ℕ) :
    Call fromPrivateProgram (CappedPrivateDescendantWalkCm.context N lo hi ctx privateCount)
      (.pair (stamps privateCount N) (.bit true)) (fee privateCount N+12) := by
  apply Call.body
  let e := TreeIO.frame (.app (.literal program) (T.arg.mk T.arg.fst))
    (CappedPrivateDescendantWalkCm.context N lo hi ctx privateCount) .nil
  have old : Within .arg e (CappedPrivateDescendantWalkCm.context N lo hi ctx privateCount) 2 := .arg
  exact ((counted N lo hi ctx privateCount N).run Within.literal (old.mk old.left)).mono (by omega)

theorem from_private (N lo hi : ℕ) (ctx : T) (privateCount : ℕ) :
    (TreeIO.body fromPrivateProgram).Exec
      (state (CappedPrivateDescendantWalkCm.context N lo hi ctx privateCount) true)
      (state (stamps privateCount N) true)
      (TreeIO.bill fromPrivateProgram (CappedPrivateDescendantWalkCm.context N lo hi ctx privateCount)
        (stamps privateCount N) true (fee privateCount N+12)) :=
  TreeIO.one (counted_from_private N lo hi ctx privateCount)

theorem narrow_pair_before {N privateCount pairs : ℕ} (within : pairs≤N)
    {rank : ℕ} (position : rank<2*pairs) :
    privateCount+rank<origin privateCount N := by unfold origin; omega

end WideDirectStampCm

#print axioms WideDirectStampCm.reached
#print axioms WideDirectStampCm.for_queue

#print axioms WideDirectStampCm.from_private
