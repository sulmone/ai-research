/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeAuxPatchIO
public import FairStoppedSuffix
import all BitTapeAuxPatchIO
import all FairStoppedSuffix

public section

/-! Install the reached Main terminal prime, slope and cutoffs in
a resident field request. -/
noncomputable section
namespace MainTerminalMountCm

open BitTape
open BitXCode (T num)
open BitYCost (Call Within)
open BitYSource.Rank (Request)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FairStoppedSuffix (Reader)
open BitTape.Trial.Auxiliary (context)

set_option autoImplicit false
set_option maxRecDepth 23500
set_option maxHeartbeats 1300000

variable {N q : ℕ}

@[expose] def mounted (source : Request N) (q : ℕ) (s : ZMod q) (M V y : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) : Request N :=
  {source with
    s := {source.s with q, M, V, slope := s.val}
    params := {source.params with
      p := q
      y := y
      Y := V
      base := V
      fast := false
      live := true
      child := fun p _ => (kids p).read}}

@[expose] def input (resident : T) (source : Request N) (q : ℕ) (s : ZMod q) (M V y : ℕ) : T :=
  .pair (Trial.request (context (.internal q s) resident) source)
    (.pair (num q) (.pair (num s.val) (.pair (num M) (.pair (num V) (num y)))))

private def body : T :=
  let request := T.arg.fst
  let strip := request.snd.fst
  let params := request.snd.snd.snd
  let key := T.arg.snd
  let p := key.fst
  let slope := key.snd.fst
  let M := key.snd.snd.fst
  let V := key.snd.snd.snd.fst
  let y := key.snd.snd.snd.snd
  let nextStrip := p.mk (M.mk (V.mk (strip.snd.snd.snd.fst.mk (strip.snd.snd.snd.snd.fst.mk slope))))
  let retained := (T.literal (.bit true)).mk params.snd.snd.snd.snd.snd.snd.snd.snd
  let controls := params.snd.snd.snd.snd.snd.fst.mk ((T.literal (.bit false)).mk retained)
  let nextParams := params.fst.mk (p.mk (y.mk (V.mk (V.mk controls))))
  let frame := request.fst.mk (nextStrip.mk (request.snd.snd.fst.mk nextParams))
  frame.mk (T.literal (.bit true))

def code : T := .pair body .nil
def block : Block Pair.Port := TreeIO.body code

@[expose] def output (resident : T) (source : Request N) (q : ℕ) (s : ZMod q) (M V y : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) : T :=
  Trial.request (context (.internal q s) resident) (mounted source q s M V y kids)

theorem counted (resident : T) (source : Request N) (s : ZMod q) (M V y : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) :
    Call code (input resident source q s M V y) (.pair (output resident source q s M V y kids) (.bit true)) 240 := by
  apply Call.body
  let e := TreeIO.frame body (input resident source q s M V y) .nil
  have x : Within T.arg e (input resident source q s M V y) 2 := .arg
  have a := x.left
  have strip := a.right.left
  have params := a.right.right.right
  have k := x.right
  have p := k.left
  have slope := k.right.left
  have M' := k.right.right.left
  have V' := k.right.right.right.left
  have y' := k.right.right.right.right
  have strip' := p.mk (M'.mk (V'.mk (strip.right.right.right.left.mk
    (strip.right.right.right.right.left.mk slope))))
  have retained := (Within.literal (y := T.bit true)).mk params.right.right.right.right.right.right.right.right
  have controls := params.right.right.right.right.right.left.mk
    ((Within.literal (y := T.bit false)).mk retained)
  have params' := params.left.mk (p.mk (y'.mk (V'.mk (V'.mk controls))))
  have frame := a.left.mk (strip'.mk (a.right.right.left.mk params'))
  exact (frame.mk (Within.literal (y := T.bit true))).mono (by decide)

theorem run (resident : T) (source : Request N) (s : ZMod q) (M V y : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) :
    block.Exec (TreeIO.state (input resident source q s M V y) true)
      (TreeIO.state (output resident source q s M V y kids) true)
      (TreeIO.bill code (input resident source q s M V y)
        (output resident source q s M V y kids) true 240) :=
  TreeIO.one (counted resident source s M V y kids)

end MainTerminalMountCm

#print axioms MainTerminalMountCm.run
