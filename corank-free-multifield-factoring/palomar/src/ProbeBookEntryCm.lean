module

public import AcceptedFieldArchiveCm
public import BitTapeRationalBranch
import all BitTapeRationalBranch

public section

/-! Decode the coefficient archive, compact the accepted records, and
install the probe callbacks on the same physical work bank. -/
noncomputable section
namespace ProbeBookEntryCm

open BitTape BitTape.Packing BitXCode
open MainInternalChildLoop (Outcome)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open RoughInitializedSetupPacket (Accepted)
open TreeIO (state tape)
open BitTape.ScanReader (waiting buffer)

abbrev Tape := Pair.Port ⊕ Bool

@[expose] def bank (s : Store Pair.Port Cell) (archive inputPrefix : List Cell) : Store Tape Cell
  | .inl i => s i
  | .inr false => archive
  | .inr true => inputPrefix

@[expose] def inputPrefix (N n A : ℕ) : List Cell :=
  [Cell.bit false] ++ tape (num N) ++ [Cell.bit false] ++ tape (num n) ++ [Cell.bit false] ++ tape (num A)

theorem prefix_tape (N n A : ℕ) (raw : T) :
    inputPrefix N n A ++ tape raw = tape (AcceptedFieldArchiveCm.mountInput N n A raw) := by
  simp [inputPrefix, tape, TreeIO.word, bits, AcceptedFieldArchiveCm.mountInput, List.append_assoc]

private def archiveLink : Link FieldArchiveDecodeCm.Tape Tape where
  toSlot | .source => some (.inr false) | .output => some (.inl .x) | _ => none
  fromSlot | .inr false => some .source | .inl .x => some .output | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro (port | b) i h
    · cases port <;> cases h; rfl
    · cases b <;> cases h; rfl

private def catLink : Link Once.Port Tape where
  toSlot | .x => some (.inr true) | .out => some (.inl .x)
  fromSlot | .inr true => some .x | .inl .x => some .out | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro (port | b) i h
    · cases port <;> cases h; rfl
    · cases b <;> cases h; rfl

private def pairLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def arm := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with | .inl .second => .push (.bit true) | _ => .stay)

def begin := ((archiveLink.subcall FieldArchiveDecodeCm.block).seq (catLink.subcall Wire.Cat.block)).seq arm

@[expose] def price (N n A : ℕ) (trees : List T) :=
  2 * TreeIO.width (FieldArchiveDecodeCm.listTree trees) + trees.length + 1 + 1 +
    (2 * (inputPrefix N n A).length + 2) + 1 + 1

theorem begin_exec (N n A : ℕ) (trees : List T) :
    begin.Exec (bank (fun _ => []) (FieldArchiveDecodeCm.archive trees) (inputPrefix N n A))
      (bank (state (AcceptedFieldArchiveCm.mountInput N n A (FieldArchiveDecodeCm.listTree trees)) true) [] [])
      (price N n A trees) := by
  let raw := tape (FieldArchiveDecodeCm.listTree trees)
  let before := bank (fun _ => []) (FieldArchiveDecodeCm.archive trees) (inputPrefix N n A)
  let mid := bank (Pair.setup raw [] [] []) [] (inputPrefix N n A)
  let ready := bank (Pair.setup (inputPrefix N n A ++ raw) [] [] []) [] []
  have decoded := archiveLink.subrun (FieldArchiveDecodeCm.run trees) (m := before) (s := mid)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (port | b) unchanged
      · cases port <;> first | rfl | cases unchanged
      · cases b <;> first | rfl | cases unchanged)
  have inputPrefix := catLink.subrun (Wire.Cat.exec (inputPrefix N n A) raw) (m := mid) (s := ready)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (port | b) unchanged
      · cases port <;> first | rfl | cases unchanged
      · cases b <;> first | rfl | cases unchanged)
  have marked : arm.Exec ready
      (bank (state (AcceptedFieldArchiveCm.mountInput N n A (FieldArchiveDecodeCm.listTree trees)) true)
        [] []) 1 := by
    apply Order.Control.exec
    rintro (port | b)
    · cases port <;> first | rfl | exact prefix_tape N n A _
    · cases b <;> rfl
  exact (decoded.seq inputPrefix).seq marked

private def project := pairLink.subcall AcceptedFieldArchiveCm.mount
private def install := pairLink.subcall SharedProbeTablesCm.install
private def pass (v : View Tape Cell) := (v (.inl .second)).isSome

private def wrapCode : T := .pair
  (.mk (.mk (.literal (.bits [])) .arg) (.literal (.bit true))) .nil

def wrap := pairLink.subcall (TreeIO.body wrapCode)

private def skip := Order.Control.one (fun (_ : View Tape Cell) _ => .stay)

private def finish := Rational.Branch.choose pass (install.seq wrap) skip

def block := (begin.seq project).seq finish

theorem setup_exec {N n cap : ℕ} (A : ℕ) {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    {m : ℕ} (nonempty : (AcceptedFieldArchiveCm.accepted outs).length = m + 1) :
    ∃ payload cost,
      RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
        (AcceptedFieldArchiveCm.accepted outs) payload ∧
      block.Exec (bank (fun _ => []) (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
        (inputPrefix N n A))
        (bank (waiting (FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n payload)
          (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
          (SharedProbeTablesCm.sizes N n payload)) []) [] []) cost := by
  obtain ⟨payload, mount, record⟩ := AcceptedFieldArchiveCm.mount_exec A valid length
  rw [nonempty] at mount
  let h := FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  let mid := bank (state (SharedProbeTablesCm.input N n m A payload) true) [] []
  have projectRun := pairLink.subrun mount
    (m := bank (state (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows)) true) [] [])
    (s := mid) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) unmatched
      · cases unmatched
      · cases b <;> rfl)
  have installRun := pairLink.subrun (SharedProbeTablesCm.install_exec N n m A payload)
    (m := mid) (s := bank (state h true) [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) unmatched
      · cases unmatched
      · cases b <;> rfl)
  have wrapCall : BitYCost.Call wrapCode h (.pair (buffer h []) (.bit true)) 7 :=
    BitYCost.Call.body (((BitYCost.Within.literal.mk BitYCost.Within.arg).mk
      BitYCost.Within.literal).mono (by decide))
  have wrapped := pairLink.subrun (TreeIO.one wrapCall)
    (m := bank (state h true) [] []) (s := bank (waiting h []) [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) unmatched
      · cases unmatched
      · cases b <;> rfl)
  have next := Rational.Branch.choose_yes (D := skip) (cond := pass) rfl (installRun.seq wrapped)
  exact ⟨payload, _, record, ((begin_exec N n A _).seq projectRun).seq next⟩

end ProbeBookEntryCm

#print axioms ProbeBookEntryCm.begin_exec
#print axioms ProbeBookEntryCm.setup_exec
