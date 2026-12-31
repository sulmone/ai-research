/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideActualFreshSetupGeometryCm
public import SetupFromGeometryCm
public import Batteries.Tactic.OpenPrivate
import all FreshSetupEntryCm
import all AfterNumericSetupCm
import all WideActualFreshSetupGeometryCm

@[expose] public section

/-! Expose the original loaded geometry port and ready bank with the
canonical reached fresh seed and the exact native opening bill. -/
noncomputable section
namespace WideCanonicalSetupFromGeometryCm

open BitTape BitXCode BitYCost
open BitTape.Compact (bin)
open FreshSetupBootCm (configured)
open FreshSetupEntryCm (bank blank)
open BitYBaseCalls (Coefficients)
open WideLiteralFreshSeedCm (actual)
open WideActualFreshSetupGeometryCm (closure)
open SetupFromGeometryCm (packet readyBank)
open private packetLink splitLink arm from FreshSetupEntryCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 5300000

def price (N n h fields : ℕ) :=
  let u := closure N n h
  let geometry := FreshSetupPacketCm.payload N n h fields u
  let header := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n u
  TreeIO.bill FreshSetupPacketCm.program (FreshSetupPacketCm.input N n h fields) geometry false
    (FreshSetupPacketCm.visits N n)+1+SetupPacketSplitCm.price header seed fields+1+1

theorem exec (N index cutoff n h fields A probeFuel : ℕ) :
    let prep := ProbeBookEntryCm.inputPrefix N n A
    let geometry := FreshSetupPacketCm.payload N n h fields (closure N n h)
    let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
    let seed := AddressPoolCm.seed N n (closure N n h)
    Coefficients N n (actual N n h) ∧
    SetupFromGeometryCm.block.Exec (bank (configured N index cutoff (packet N n h fields)) (blank prep probeFuel) [] [])
      (bank (configured N index cutoff geometry false) (readyBank N n h fields A probeFuel (actual N n h))
        (TreeIO.tape (.pair addr seed)) (bin fields)) (price N n h fields) := by
  intro prep geometry addr seed
  obtain ⟨coeff,made⟩ := WideActualFreshSetupGeometryCm.exec N n h fields
  let dataPacket := FreshSetupPacketCm.payload N n h fields (closure N n h)
  let planned := bank (configured N index cutoff (packet N n h fields)) (blank prep probeFuel) [] []
  let data := bank (configured N index cutoff geometry false) (blank prep probeFuel) [] []
  let held (flag : Bool) := bank (configured N index cutoff geometry false)
    (FreshSetupPhaseCm.bank (AddressPoolCm.bank (TreeIO.state addr flag) seed fields []) prep probeFuel)
      (TreeIO.tape (.pair addr seed)) (bin fields)
  have packetRun := packetLink.subrun made (m := planned) (s := data)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((i | (_ | (_ | b))) | scratch) h
      · cases i <;> first | rfl | cases h
      · rfl
      · rfl
      · cases b <;> rfl
      · cases scratch <;> rfl)
  have split := splitLink.subrun (SetupPacketSplitCm.exec addr seed fields) (m := data) (s := held false)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((i | ((j | (_ | side)) | (_ | extra))) | scratch) h
      · cases i <;> rfl
      · cases j <;> first | rfl | cases h
      · cases h
      · cases side <;> first | rfl | cases h
      · rfl
      · cases extra <;> rfl
      · cases scratch <;> cases h)
  have flag : arm.Exec (held false) (held true) 1 := by
    apply Order.Control.exec
    rintro ((i | ((j | (_ | side)) | (_ | extra))) | scratch)
    · rfl
    · cases j <;> rfl
    · rfl
    · cases side <;> rfl
    · rfl
    · cases extra <;> rfl
    · cases scratch <;> rfl
  exact ⟨coeff,(packetRun.seq split).seq flag⟩

end WideCanonicalSetupFromGeometryCm

#print axioms WideCanonicalSetupFromGeometryCm.exec
