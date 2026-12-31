module

public import FreshSetupBootCm
public import FreshSetupPacketCm
public import SetupPacketSplitCm
public import FreshSetupPhaseCm

public section

/-! Prepare the live setup bank from the ordinary compact input.
The configured probe prefix and probe counter are retained. -/
noncomputable section
namespace FreshSetupEntryCm

open BitTape BitXCode BitYCost
open BitTape.Compact (Stack bin source)
open FreshSetupBootCm (Knobs configured)
open BitYBaseCalls (Coefficients initBody)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

abbrev Tape := (Stack ⊕ FreshSetupPhaseCm.Tape) ⊕ Bool

@[expose] def bank (publicState : Store Stack Cell) (localState : Store FreshSetupPhaseCm.Tape Cell)
    (middle count : List Cell) : Store Tape Cell
  | .inl (.inl i) => publicState i
  | .inl (.inr i) => localState i
  | .inr false => middle
  | .inr true => count

private def bootLink : Link Stack Tape where
  toSlot i := some (.inl (.inl i))
  fromSlot | .inl (.inl i) => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro ((_ | _) | _) i h <;> cases h; rfl

private def packetLink : Link Pair.Port Tape where
  toSlot
    | .x => some (.inl (.inl .d))
    | .arg => none
    | .first => some (.inl (.inl .clock))
    | .second => some (.inl (.inl .flag))
  fromSlot
    | .inl (.inl .d) => some .x
    | .inl (.inl .clock) => some .first
    | .inl (.inl .flag) => some .second
    | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((port | _) | _) i h
    · cases port <;> cases h <;> rfl
    · cases h
    · cases h

private def splitLink : Link SetupPacketSplitCm.Tape Tape where
  toSlot
    | .packet => some (.inl (.inl .d))
    | .middle => some (.inr false)
    | .count => some (.inr true)
    | .header => some (.inl (.inr (.inl (.inl .x))))
    | .seed => some (.inl (.inr (.inl (.inr (some false)))))
    | .fuel => some (.inl (.inr (.inl (.inr none))))
  fromSlot
    | .inl (.inl .d) => some .packet
    | .inr false => some .middle
    | .inr true => some .count
    | .inl (.inr (.inl (.inl .x))) => some .header
    | .inl (.inr (.inl (.inr (some false)))) => some .seed
    | .inl (.inr (.inl (.inr none))) => some .fuel
    | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((port | ((tape | (_ | s)) | _)) | scratch) i h
    · cases port <;> cases h; rfl
    · cases tape <;> cases h; rfl
    · cases h; rfl
    · cases s <;> cases h; rfl
    · cases h
    · cases scratch <;> cases h <;> rfl

private def arm := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with | .inl (.inr (.inl (.inl .second))) => .push (.bit true) | _ => .stay)

def block (K : Knobs) :=
  (((bootLink.subcall (FreshSetupBootCm.numeric K)).seq (packetLink.subcall FreshSetupPacketCm.block)).seq
    (splitLink.subcall SetupPacketSplitCm.block)).seq arm

@[expose] def blank (prep : List Cell) (probeFuel : ℕ) : Store FreshSetupPhaseCm.Tape Cell :=
  FreshSetupPhaseCm.bank (fun _ => []) prep probeFuel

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
      (block K).Exec (bank (source N index cutoff) (blank prep probeFuel) [] [])
        (bank (configured N index cutoff packet false)
          (FreshSetupPhaseCm.bank ready prep probeFuel)
          (TreeIO.tape (.pair addr seed)) (bin fields)) work := by
  intro q n h fields index cutoff prep
  obtain ⟨built, coeff, made⟩ := FreshSetupPacketCm.exec N n h fields
  let closure := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let packet := FreshSetupPacketCm.payload N n h fields closure
  let addr := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n closure
  let initial := bank (source N index cutoff) (blank prep probeFuel) [] []
  let planned := bank (configured N index cutoff (Stage3NumericMountCm.plan q)) (blank prep probeFuel) [] []
  let data := bank (configured N index cutoff packet false) (blank prep probeFuel) [] []
  let held (flag : Bool) := bank (configured N index cutoff packet false)
    (FreshSetupPhaseCm.bank (AddressPoolCm.bank (TreeIO.state addr flag) seed fields []) prep probeFuel)
      (TreeIO.tape (.pair addr seed)) (bin fields)
  have boot := bootLink.subrun (FreshSetupBootCm.coppersmith_exec K N k pos) (m := initial) (s := planned)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((i | (_ | (_ | b))) | scratch) h
      · cases h
      · rfl
      · rfl
      · cases b <;> rfl
      · cases scratch <;> rfl)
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
  exact ⟨built, _, coeff, ((boot.seq packetRun).seq split).seq flag⟩


private def setupLink : Link FreshSetupPhaseCm.Tape Tape where
  toSlot i := some (.inl (.inr i))
  fromSlot | .inl (.inr i) => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro ((_ | _) | _) i h <;> cases h; rfl

def full (K : Knobs) := (block K).draw.seq (setupLink.drawSub FreshSetupPhaseCm.block)

@[expose] def prepared (q : Stage3NumericMountCm.Query) (A probeFuel : ℕ) (built : T) : Store FreshSetupPhaseCm.Tape Cell :=
  let n := Stage3NumericMountCm.degree q - 2
  let h := Stage3NumericMountCm.height q
  let u := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let addr := ScanReader.buffer (FreshAddressTapeCm.header q.N h) []
  let raw := AddressPoolCm.bank (TreeIO.state addr true) (AddressPoolCm.seed q.N n u)
    (Stage3NumericMountCm.fields q) []
  FreshSetupPhaseCm.bank raw (ProbeBookEntryCm.inputPrefix q.N n A) probeFuel

set_option linter.constructorNameAsVariable false in
theorem full_exec (K : Knobs) (N k : ℕ) (pos : 0 < N) (A probeFuel : ℕ)
    (resume : ∀ built, Coefficients N (Stage3NumericMountCm.degree (K.query N pos) - 2) built →
      ∃ final coins paid, FreshSetupPhaseCm.block.Exec (prepared (K.query N pos) A probeFuel built) final coins paid) :
    let q := K.query N pos
    let index := BitTapeClockCm.packedIndex k N
    let cutoff := BitYCutoffCm.f k N
    ∃ final coins paid,
      (full K).Exec (bank (source N index cutoff)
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

end FreshSetupEntryCm

#print axioms FreshSetupEntryCm.exec
#print axioms FreshSetupEntryCm.full_exec
