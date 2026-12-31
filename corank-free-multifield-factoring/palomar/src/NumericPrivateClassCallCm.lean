/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateClassCm
public import BitTapePrivateCaptureClass
import all BitTapePrivateCaptureClass

@[expose] public section

/-! Prepare the physical class call from the actual binary modulus
and raw-array length already on the caller's tape. -/
noncomputable section
namespace NumericPrivateClassCallCm

open BitTape BitXCode BitYCost
open TreeIO (state width)
open KalaiClassLaw (Reduced)
open BitTape.Private.Capture.ClassCall (zeros zerosCode margin readSize)

set_option maxRecDepth 28000
set_option maxHeartbeats 3900000

def body : T :=
  let k := T.fst .arg
  let n := T.snd .arg
  let raw := k
  let pad := T.app (.literal zerosCode) (margin n)
  .mk (.mk (.literal .nil) (.mk (.mk n raw) pad)) (.literal (.bit true))
def code := T.pair body .nil
def block := (TreeIO.body code).draw.seq NumericPrivateClassCm.block

def prepVisits (_k N : ℕ) := 10000*(N.size+20)^2
def price (k N : ℕ) := TreeIO.bill code (.pair (num k) (num N)) (ScanReader.buffer (NumericPrivateClassCm.header k N) []) true
  (prepVisits k N)+1+NumericPrivateClassCm.price k N



theorem prepare (k N : ℕ) :
    Call code (.pair (num k) (num N)) (.pair (ScanReader.buffer (NumericPrivateClassCm.header k N) []) (.bit true)) (prepVisits k N) := by
  apply Call.body
  let e := TreeIO.frame body (.pair (num k) (num N)) .nil
  have t : Within .arg e (.pair (num k) (num N)) 2 := .arg
  have raw := t.left
  have size := BitYPre.size_apply t.right
  have start := BitYPre.add_apply size (Within.literal (y:=num 2))
  have four := BitYPre.mul_apply (Within.literal (y:=num 4)) start
  have bumped := BitYPre.add_apply four (Within.literal (y:=num 2))
  have addWidth := BitYPre.size_self (N.size+2)
  have mulWidth := BitYPre.size_self (4*(N.size+2))
  have padWidth := BitYPre.size_self (BitXUncut.margin N)
  have ds : (2:ℕ).size=2 := by decide
  have fs : (4:ℕ).size=3 := by decide
  rw [ds,fs] at bumped
  have pad := (zeros (BitXUncut.margin N) _ padWidth).run Within.literal bumped
  have next := (Within.literal (y:=T.nil)).mk ((t.right.mk raw).mk pad)
  refine (next.mk (Within.literal (y:=T.bit true))).mono ?_
  unfold prepVisits BitXUncut.margin
  nlinarith only [addWidth,mulWidth,BitYPre.size_self N.size, Nat.zero_le N.size]

theorem run {k N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    {w t : List Bool} {r : Option (Reduced N)} (margin : BitXUncut.margin N≤t.length)
    (hit : NumericPrivateDrawCm.cursor rh grh k N w=(r,t)) :
    ∃ u,w=u++t ∧ block.Exec (state (.pair (num k) (num N)) true) (NumericPrivateClassCm.output r) u (price k N) := by
  obtain ⟨u,wu,r⟩ := NumericPrivateClassCm.exec rh grh odd margin hit
  have call := (TreeIO.one (prepare k N)).draw.seq r
  rw [List.nil_append] at call
  exact ⟨u,wu,call⟩




end NumericPrivateClassCallCm

#print axioms NumericPrivateClassCallCm.run
