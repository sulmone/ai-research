/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AfterNumericSetupCm
public import Batteries.Tactic.OpenPrivate
import all FreshSetupEntryCm
import all AfterNumericSetupCm
import all FreshSetupPacketCm

@[expose] public section

/-! The prepared setup reads numeric geometry. Its code is shared by
the exact and rational degree decoders. -/
noncomputable section
namespace SetupFromGeometryCm

open BitTape BitXCode BitYCost
open BitTape.Compact (bin)
open FreshSetupBootCm (configured)
open FreshSetupEntryCm (bank blank)
open BitYBaseCalls (Coefficients initBody)
open private packetLink splitLink arm setupLink from FreshSetupEntryCm

set_option maxRecDepth 38000
set_option maxHeartbeats 4600000

abbrev block := AfterNumericSetupCm.block
abbrev full := AfterNumericSetupCm.full

def packet (N n h fields : ℕ) :=
  T.pair (num N) (.pair (num n) (.pair (num h) (num fields)))

def readyBank (N n h fields A fuel : ℕ) (built : T) : Store FreshSetupPhaseCm.Tape Cell :=
  let closure := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n closure
  FreshSetupPhaseCm.bank (AddressPoolCm.bank (TreeIO.state addr true) seed fields [])
    (ProbeBookEntryCm.inputPrefix N n A) fuel

theorem exec (N index cutoff n h fields A probeFuel : ℕ) :
    let prep := ProbeBookEntryCm.inputPrefix N n A
    ∃ built work, Coefficients N n built ∧
      let closure := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
      let dataPacket := FreshSetupPacketCm.payload N n h fields closure
      let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
      let seed := AddressPoolCm.seed N n closure
      block.Exec (bank (configured N index cutoff (packet N n h fields)) (blank prep probeFuel) [] [])
        (bank (configured N index cutoff dataPacket false)
          (readyBank N n h fields A probeFuel built)
          (TreeIO.tape (.pair addr seed)) (bin fields)) work := by
  intro prep
  obtain ⟨built, coeff, made⟩ := FreshSetupPacketCm.exec N n h fields
  let closure := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let dataPacket := FreshSetupPacketCm.payload N n h fields closure
  let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n closure
  let planned := bank (configured N index cutoff (packet N n h fields)) (blank prep probeFuel) [] []
  let data := bank (configured N index cutoff dataPacket false) (blank prep probeFuel) [] []
  let held (flag : Bool) := bank (configured N index cutoff dataPacket false)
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
  exact ⟨built, _, coeff, (packetRun.seq split).seq flag⟩


theorem full_exec (N index cutoff n h fields A fuel : ℕ)
    (resume : ∀ built, Coefficients N n built →
      ∃ final coins paid, FreshSetupPhaseCm.block.Exec (readyBank N n h fields A fuel built) final coins paid) :
    ∃ final coins work, full.Exec
      (bank (configured N index cutoff (packet N n h fields))
        (blank (ProbeBookEntryCm.inputPrefix N n A) fuel) [] []) final coins work := by
  obtain ⟨built, _, certified, initialized⟩ := exec N index cutoff n h fields A fuel
  obtain ⟨out, coins, cost, reached⟩ := resume built certified
  let u := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let header := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n u
  let publicState := configured N index cutoff (FreshSetupPacketCm.payload N n h fields u) false
  let mid := TreeIO.tape (.pair header seed)
  let used := bin fields
  have linked := setupLink.drawRun reached
    (m := bank publicState (readyBank N n h fields A fuel built) mid used)
    (s := bank publicState out mid used)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b) h
      · rfl
      · cases h
      · cases b <;> rfl)
  exact ⟨_, _, _, by simpa only [full, AfterNumericSetupCm.full, block, List.nil_append] using
    initialized.draw.seq linked⟩

end SetupFromGeometryCm

#print axioms SetupFromGeometryCm.exec

#print axioms SetupFromGeometryCm.full_exec
