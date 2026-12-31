/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshSetupEntryCm
public import Batteries.Tactic.OpenPrivate
import all FreshSetupEntryCm

public section

/-! Continue live compact setup after any verified physical producer of
the numerical address plan. The next stages share the original tapes. -/
noncomputable section
namespace AfterNumericSetupCm

open BitTape BitXCode BitYCost
open BitTape.Compact (bin)
open FreshSetupBootCm (Knobs configured)
open FreshSetupEntryCm (bank blank prepared)
open BitYBaseCalls (Coefficients initBody)
open private packetLink splitLink arm setupLink from FreshSetupEntryCm

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def block := ((packetLink.subcall FreshSetupPacketCm.block).seq
  (splitLink.subcall SetupPacketSplitCm.block)).seq arm

def full := block.draw.seq (setupLink.drawSub FreshSetupPhaseCm.block)

set_option linter.constructorNameAsVariable false in
theorem exec (K : Knobs) (N k : ℕ) (pos : 0 < N) (A probeFuel : ℕ) :
    let q := K.query N pos
    let n := Stage3NumericMountCm.degree q - 2
    let h := Stage3NumericMountCm.height q
    let fields := Stage3NumericMountCm.fields q
    let index := BitTapeClockCm.packedIndex k N
    let cutoff := BitYCutoffCm.f k N
    let prep := ProbeBookEntryCm.inputPrefix N n A
    ∃ built work, Coefficients N n built ∧
      let closure := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
      let packet := FreshSetupPacketCm.payload N n h fields closure
      let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
      let seed := AddressPoolCm.seed N n closure
      let ready := AddressPoolCm.bank (TreeIO.state addr true) seed fields []
      block.Exec (bank (configured N index cutoff (Stage3NumericMountCm.plan q)) (blank prep probeFuel) [] [])
        (bank (configured N index cutoff packet false)
          (FreshSetupPhaseCm.bank ready prep probeFuel)
          (TreeIO.tape (.pair addr seed)) (bin fields)) work := by
  intro q n h fields index cutoff prep
  obtain ⟨built, coeff, made⟩ := FreshSetupPacketCm.exec N n h fields
  let closure := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let packet := FreshSetupPacketCm.payload N n h fields closure
  let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n closure
  let planned := bank (configured N index cutoff (Stage3NumericMountCm.plan q)) (blank prep probeFuel) [] []
  let data := bank (configured N index cutoff packet false) (blank prep probeFuel) [] []
  let held (flag : Bool) := bank (configured N index cutoff packet false)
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

set_option linter.constructorNameAsVariable false in
theorem full_exec (K : Knobs) (N k : ℕ) (pos : 0 < N) (A probeFuel : ℕ)
    (resume : ∀ built, Coefficients N (Stage3NumericMountCm.degree (K.query N pos) - 2) built →
      ∃ final coins paid, FreshSetupPhaseCm.block.Exec (prepared (K.query N pos) A probeFuel built) final coins paid) :
    let q := K.query N pos
    let index := BitTapeClockCm.packedIndex k N
    let cutoff := BitYCutoffCm.f k N
    ∃ final coins paid,
      full.Exec (bank (configured N index cutoff (Stage3NumericMountCm.plan q))
        (blank (ProbeBookEntryCm.inputPrefix N (Stage3NumericMountCm.degree q - 2) A) probeFuel) [] [])
        final coins paid := by
  intro q index cutoff
  obtain ⟨built, _, certified, initialized⟩ := exec K N k pos A probeFuel
  obtain ⟨out, coins, cost, reached⟩ := resume built certified
  let n := Stage3NumericMountCm.degree q - 2
  let h := Stage3NumericMountCm.height q
  let slots := Stage3NumericMountCm.fields q
  let u := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let packet := FreshSetupPacketCm.payload N n h slots u
  let header := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n u
  let publicState := configured N index cutoff packet false
  let mid := TreeIO.tape (.pair header seed)
  let used := bin slots
  have linked := setupLink.drawRun reached
    (m := bank publicState (prepared q A probeFuel built) mid used)
    (s := bank publicState out mid used)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b) h
      · rfl
      · cases h
      · cases b <;> rfl)
  have total := initialized.draw.seq linked
  rw [List.nil_append] at total
  exact ⟨_, _, _, total⟩

end AfterNumericSetupCm

#print axioms AfterNumericSetupCm.exec
#print axioms AfterNumericSetupCm.full_exec
