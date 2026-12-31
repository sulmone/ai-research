/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedContextCodecCm
public import FreshSetupPacketCm
import all WideReachedResidentRowCm
import all FreshSetupPacketCm

public section

/-! Decode the reached wide setup packet and singleton accepted row
into the direct queue's literal resident context. -/
noncomputable section
namespace WideDirectContextBlockCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open WideAuxNumericScheduleCm (Rates mount)
open WideReachedContextCodecCm (Input)

set_option maxRecDepth 28000
set_option maxHeartbeats 5400000

@[expose] def payload (x : Input) (u : T) := FreshSetupPacketCm.payload x.row.N x.row.n x.row.height 1 u

@[expose] def input (x : Input) (u : T) :=
  T.pair (payload x u) (.pair (WideReachedResidentRowCm.entry x.row) (WideReachedResidentRowCm.stamps x.row))

@[expose] def mounted (rates : Rates) (x : Input) := mount rates (WideReachedResidentRowCm.resident x.rh x.grh x.row)

private def normalizeBody : T :=
  let body := T.arg.fst
  let header := body.fst.snd
  let N := header.fst
  let n := body.snd.fst.snd.snd.snd.fst
  let h := header.snd.fst
  let geometry := N.mk (n.mk (h.mk body.snd.snd))
  (geometry.mk T.arg.snd).mk (.literal (.bit true))

def normalize := T.pair normalizeBody .nil

theorem normalized (x : Input) (u : T) :
    Call normalize (input x u) (.pair (WideReachedResidentRowCm.input x.row) (.bit true)) 50 := by
  apply Call.body
  let ρ := TreeIO.frame normalizeBody (input x u) .nil
  have a : Within .arg ρ (input x u) 2 := .arg
  have root := a.left
  have header := root.left.right
  have n := root.right.left.right.right.right.left
  have geometry := header.left.mk (n.mk (header.right.left.mk root.right.right))
  exact ((geometry.mk a.right).mk Within.literal).mono (j:=50) (by decide)

def block (rates : Rates) :=
  ((TreeIO.body normalize).seq WideReachedResidentRowCm.block).seq
    (TreeIO.body (WideReachedContextCodecCm.program rates))

def fee (rates : Rates) (x : Input) (u : T) :=
  TreeIO.bill normalize (input x u) (WideReachedResidentRowCm.input x.row) true 50+1+
    TreeIO.bill WideReachedResidentRowCm.program (WideReachedResidentRowCm.input x.row)
      (WideReachedResidentRowCm.output x.rh x.grh x.row) true (WideReachedResidentRowCm.fee x.row)+1+
    TreeIO.bill (WideReachedContextCodecCm.program rates) (WideReachedContextCodecCm.input x)
      (WideReachedContextCodecCm.output rates x) true (WideReachedContextCodecCm.fare rates (WideReachedContextCodecCm.room x))

theorem reached (rates : Rates) (x : Input) (u : T) :
    (block rates).Exec (state (input x u) true)
      (state (WideAuxJobInputCm.context x.row.ordinal (WideAuxSourceCm.mount (mounted rates x).field x.row.occurrence)) true)
      (fee rates x u) := by
  exact ((TreeIO.one (normalized x u)).seq (TreeIO.one (WideReachedResidentRowCm.counted x.rh x.grh x.row))).seq
    (TreeIO.one (WideReachedContextCodecCm.mounted rates x))

theorem ready (rates : Rates) (x : Input) (W : ℕ) (sized : (mounted rates x).field.Bound W)
    (children : 3*x.row.N.size+1≤W) : WideDirectCoefficientCm.Ready (mounted rates x) W :=
  ⟨sized,children,rfl⟩

end WideDirectContextBlockCm

#print axioms WideDirectContextBlockCm.reached
#print axioms WideDirectContextBlockCm.ready
