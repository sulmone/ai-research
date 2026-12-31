/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapePrivateCaptureSlotRun
public import BitTapePrivateCaptureClass
import all BitTapePrivateCaptureSlotRun
import all BitTapePrivateCaptureClass

public section

/-! Use the genuine first class reply as the resident shared pair
for every raw slot of the ten-screen array. -/
noncomputable section
namespace PrivateSharedBootCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps zeroCounts)
open BitTape.Private.Capture (config counts)

@[expose] def input (N k : ℕ) (context : T) (caps : Caps) :=
  T.pair (.pair (num k) (num N)) (.pair context (config caps))

@[expose] def model {N : ℕ} (ctx : T) (caps : Caps) (I : Reduced N) :=
  BitTape.Private.Capture.Slot.model N ctx (.ofAccepted I) caps 1 0 zeroCounts

private def prepare : T := .pair (.mk T.arg.fst (.literal (.bit true))) .nil

private def closeBody : T :=
  let r := T.arg.fst.fst
  let old := T.arg.snd
  let static := T.literal (.pair (num 1) (.pair (num 0) (counts zeroCounts)))
  let packet := old.fst.snd.mk (r.mk (old.snd.snd.mk static))
  .branch r (.literal (.pair .nil .nil)) (.mk (packet.mk old.snd.fst) (.literal (.bit true)))

private def commit : T := .pair closeBody .nil

def block := Suspend.step prepare commit BitTape.Private.Capture.ClassCall.block

@[expose] def output {N : ℕ} (ctx : T) (caps : Caps) : Option (Reduced N) → T
  | none => .nil
  | some I => model ctx caps I

private theorem prepare_call (N k : ℕ) (ctx : T) (caps : Caps) :
    Call prepare (input N k ctx caps) (.pair (.pair (num k) (num N)) (.bit true)) 10 :=
  Call.body ((Within.arg.left.mk Within.literal).mono (by decide))

private theorem commit_call (N k : ℕ) (ctx : T) (caps : Caps) (I : Option (Reduced N)) :
    Call commit (.pair (BitTape.Private.Class.returned I) (input N k ctx caps))
      (.pair (output ctx caps I) (.bit I.isSome)) 80 := by
  apply Call.body
  let env := TreeIO.frame closeBody (.pair (BitTape.Private.Class.returned I) (input N k ctx caps)) .nil
  have ready : Within .arg env (.pair (BitTape.Private.Class.returned I) (input N k ctx caps)) 2 := Within.arg
  cases I with
  | none => exact (ready.left.left.no Within.literal).mono (by decide)
  | some I =>
    have pair := ready.left.left
    have n := ready.right.left.right
    have settled := n.mk (pair.mk (ready.right.right.right.mk (Within.literal (y := T.pair (num 1) (.pair (num 0) (counts zeroCounts))))))
    have built := settled.mk ready.right.right.left
    exact (pair.yes (built.mk Within.literal)).mono (by decide)

theorem run {N k : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (ctx : T) (caps : Caps) {coins tail : List Bool} {I : Option (Reduced N)}
    (margin : BitXUncut.margin N ≤ tail.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (I, tail)) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (TreeIO.state (input N k ctx caps) true)
        (TreeIO.state (output ctx caps I) I.isSome) used work := by
  obtain ⟨used, split, draw⟩ := BitTape.Private.Capture.ClassCall.run rh grh odd margin sample
  exact ⟨used, _, split, Suspend.go (prepare_call N k ctx caps) draw (commit_call N k ctx caps I)⟩

end PrivateSharedBootCm

#print axioms PrivateSharedBootCm.run
