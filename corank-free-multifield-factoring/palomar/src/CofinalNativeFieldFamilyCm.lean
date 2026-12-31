/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactSourcePlanCm
public import ResidentAcceptedFamilyCm
public import RetimedMainNoiseResidentCm
public import Batteries.Tactic.OpenPrivate
import all CompactSourcePlanCm

public section

/-! Recover the executable field family from the live accepted archive
and its saved coefficient initializer. The setup tapes stay resident. -/
noncomputable section
namespace CofinalNativeFieldFamilyCm

open BitTape BitXCode BitYCost
open TreeIO (tape state)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open CompactSourceArchivePlanCm (savedHeader)
open CompactSourcePlanCm (Tape bank headerPort archivePort)
open private readArchive archive_run addPart add_run arm pairLink from CompactSourcePlanCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8400000
set_option synthInstance.maxSize 165000

private def family : T :=
  let saved := T.outer.fst.fst.snd
  let n := saved.snd.snd.snd.fst
  let N := saved.snd.snd.fst
  let seed := saved.snd.snd.snd.snd.fst
  T.app (.literal ResidentAcceptedFamilyCm.program) (N.mk (n.mk (T.arg.snd.mk seed)))

private def body : T := .app (.lam family) (.app (.literal AcceptedFieldArchiveCm.code) T.arg.snd)
def program : T := .pair body .nil

@[expose] def input (N n Q r : ℕ) (seed : T) (rows : List T) : T :=
  .pair (savedHeader N n Q r seed) (AcceptedFieldArchiveCm.cells rows)

@[expose] def inputWith (σ N n Q r : ℕ) (seed : T) (rows : List T) : T :=
  .pair (RetimedMainNoiseResidentCm.header σ N n Q r seed) (AcceptedFieldArchiveCm.cells rows)

@[expose] def visits (size cap : ℕ) := size * AcceptedFieldArchiveCm.lapFee cap + 160

private theorem family_call_sigma (σ N n Q r accepted : ℕ) (seed payload : T) (rows : List T) (cap : ℕ)
    (kept : Call AcceptedFieldArchiveCm.code (AcceptedFieldArchiveCm.cells rows)
      (.pair (num accepted) payload) (rows.length * AcceptedFieldArchiveCm.lapFee cap + 5)) :
    Call program (inputWith σ N n Q r seed rows) (.pair (ResidentAcceptedFamilyCm.output N n payload seed) (.bit true))
      (visits rows.length cap) := by
  apply Call.body
  let rho := TreeIO.frame body (inputWith σ N n Q r seed rows) .nil
  have original : Within .arg rho (inputWith σ N n Q r seed rows) 2 := .arg
  have acceptedRows := kept.run Within.literal original.right
  let endEnv := TreeIO.frame family (.pair (num accepted) payload) rho
  have old : Within .outer endEnv rho 3 := Within.outer
  have header := old.left.left.right
  have modulus : Within T.outer.fst.fst.snd.snd.snd.fst endEnv (num N) 9 := header.right.right.left
  have degree : Within T.outer.fst.fst.snd.snd.snd.snd.fst endEnv (num n) 10 := header.right.right.right.left
  have init : Within T.outer.fst.fst.snd.snd.snd.snd.snd.fst endEnv seed 11 := header.right.right.right.right.left
  have got : Within .arg endEnv (.pair (num accepted) payload) 2 := .arg
  have call := (ResidentAcceptedFamilyCm.counted N n payload seed).run Within.literal
    (modulus.mk (degree.mk (got.right.mk init)))
  exact (Within.app Within.lam acceptedRows call).mono (by unfold visits; omega)

def block := ((readArchive.seq (addPart headerPort)).seq arm).seq (pairLink.subcall (TreeIO.body program))

theorem reached_sigma {N n : ℕ} (s : Store FreshSetupEntryCm.Tape Cell) (σ Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : s archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : s headerPort = tape (RetimedMainNoiseResidentCm.header σ N n Q r seed)) :
    ∃ payload work, RL (BitYSetup.PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
      block.Exec (bank s [] [] [] []) (bank s (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]) work := by
  obtain ⟨payload, kept, repr⟩ := AcceptedFieldArchiveCm.project_call typed length
  let rowsTree := AcceptedFieldArchiveCm.cells rows
  let raw := tape rowsTree
  let packed := Cell.bit false :: (s headerPort ++ raw)
  let armed := bank s packed [] [] [.bit true]
  have decoded := CompactSourcePlanCm.decode_valid (rows.map fun y => T.pair y .nil)
  rw [← archive] at decoded
  have a := archive_run s [] raw decoded
  have b := add_run s headerPort raw []
  have c : arm.Exec (bank s packed [] [] []) armed 1 := by
    apply Order.Control.exec
    rintro (_ | p)
    · rfl
    · cases p <;> rfl
  have same : packed = tape (inputWith σ N n Q r seed rows) := by
    simp [packed, header, raw, rowsTree, inputWith, tape, TreeIO.word, bits]
  have call := family_call_sigma σ N n Q r (AcceptedFieldArchiveCm.accepted outs).length seed payload rows cap kept
  have d := pairLink.subrun (TreeIO.one call) (m := armed)
    (s := bank s (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true])
    (by intro i; cases i <;> first | rfl | exact same.symm) (fun _ => rfl)
    (by rintro (_ | _) off; rfl; cases off)
  exact ⟨payload, _, repr, ((a.seq b).seq c).seq d⟩

theorem reached {N n : ℕ} (s : Store FreshSetupEntryCm.Tape Cell) (Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : s archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : s headerPort = tape (savedHeader N n Q r seed)) :
    ∃ payload work, RL (BitYSetup.PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
      block.Exec (bank s [] [] [] []) (bank s (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]) work :=
  reached_sigma s (SharedRootDrawCm.noise N) Q r cap seed typed length archive header

end CofinalNativeFieldFamilyCm

#print axioms CofinalNativeFieldFamilyCm.reached_sigma
#print axioms CofinalNativeFieldFamilyCm.reached
