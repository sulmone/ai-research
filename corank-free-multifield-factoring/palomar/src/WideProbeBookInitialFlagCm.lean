/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ProbeBookEntryCm
public import Batteries.Tactic.OpenPrivate
import all ProbeBookEntryCm
import all AcceptedFieldArchiveCm

@[expose] public section

/-! The existing compact book setup accepts the flag retained by fresh
auxiliary setup. Its first tree interpreter clear pays for that cell. -/
noncomputable section
namespace WideProbeBookInitialFlagCm

open BitTape BitXCode BitYCost BitTape.Packing
open MainInternalChildLoop (Outcome)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open RoughInitializedSetupPacket (Accepted)
open TreeIO (state tape)
open BitTape.ScanReader (waiting buffer)
open ProbeBookEntryCm (Tape bank inputPrefix)
open private archiveLink catLink arm pairLink project install pass wrapCode skip finish from ProbeBookEntryCm

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 5900000

theorem tree {p x y : T} {b : Bool} {n : ℕ} (call : Call p x (.pair y (.bit b)) n) (flags : List Cell) :
    (TreeIO.body p).Exec (Pair.setup (tape x) [] [] (.bit true::flags)) (state y b)
      (TreeIO.bill p x y b n+flags.length) := by
  have r := Pair.exec (TreeIO.counted call)
  rw [Pair.input,Pair.output,TreeIO.bin_token,TreeIO.bin_token] at r
  have a := Block.clear_exec (m:=Pair.setup (tape x) [] [] (.bit true::flags))
    (s:=Pair.setup (tape x) (Compact.bin 0) [] []) (a:=.bit true::flags) .second rfl rfl
    (by intro j e;cases j <;> first | rfl | cases (e rfl))
  let t := Pair.setup [] [] (tape y) (Compact.bin b.toNat)
  have u := Block.clear_exec (m:=Pair.setup (tape x) [] (tape y) (Compact.bin b.toNat)) (s:=t)
    (a:=tape x) .x rfl rfl (by intro j e;cases j <;> first | rfl | cases (e rfl))
  have v := Block.move_exec (m:=t) (s:=state y b) (a:=tape y) .first .x (by nofun)
    rfl rfl rfl rfl (by intro j e f;cases j <;> first | rfl | exact (e rfl).elim | exact (f rfl).elim)
  rw [TreeIO.tape_len] at u v
  have run := ((a.seq r).seq u).seq v
  exact run.mono (by simp only [List.length_cons,TreeIO.bill]; omega)

theorem begin (N n A : ℕ) (trees : List T) (flags : List Cell) :
    ProbeBookEntryCm.begin.Exec (bank (Pair.setup [] [] [] flags) (FieldArchiveDecodeCm.archive trees) (inputPrefix N n A))
      (bank (Pair.setup (tape (AcceptedFieldArchiveCm.mountInput N n A (FieldArchiveDecodeCm.listTree trees)))
        [] [] (.bit true::flags)) [] []) (ProbeBookEntryCm.price N n A trees) := by
  let raw := tape (FieldArchiveDecodeCm.listTree trees)
  let before := bank (Pair.setup [] [] [] flags) (FieldArchiveDecodeCm.archive trees) (inputPrefix N n A)
  let mid := bank (Pair.setup raw [] [] flags) [] (inputPrefix N n A)
  let ready := bank (Pair.setup (inputPrefix N n A ++ raw) [] [] flags) [] []
  have decoded := archiveLink.subrun (FieldArchiveDecodeCm.run trees) (m:=before) (s:=mid)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (port|b) off
      · cases port <;> first | rfl | cases off
      · cases b <;> first | rfl | cases off)
  have added := catLink.subrun (Wire.Cat.exec (inputPrefix N n A) raw) (m:=mid) (s:=ready)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (port|b) off
      · cases port <;> first | rfl | cases off
      · cases b <;> first | rfl | cases off)
  have marked : arm.Exec ready
      (bank (Pair.setup (tape (AcceptedFieldArchiveCm.mountInput N n A (FieldArchiveDecodeCm.listTree trees)))
        [] [] (.bit true::flags)) [] []) 1 := by
    apply Order.Control.exec
    rintro (port|b)
    · cases port <;> first | rfl | exact ProbeBookEntryCm.prefix_tape N n A _
    · cases b <;> rfl
  exact (decoded.seq added).seq marked

theorem setup {N n cap : ℕ} (A : ℕ) (flags : List Cell)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length≤cap)
    {m : ℕ} (nonempty : (AcceptedFieldArchiveCm.accepted outs).length=m+1) :
    ∃ payload cost,
      RL (PricedRow n (BitYProbeCount.access (n+3)+20)) (AcceptedFieldArchiveCm.accepted outs) payload ∧
      ProbeBookEntryCm.block.Exec
        (bank (Pair.setup [] [] [] flags) (FieldArchiveDecodeCm.archive (rows.map fun y=>.pair y .nil)) (inputPrefix N n A))
        (bank (waiting (FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n payload)
          (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
          (SharedProbeTablesCm.sizes N n payload)) []) [] []) cost := by
  obtain ⟨payload,mount,record⟩ := AcceptedFieldArchiveCm.mount_call A valid length
  rw [nonempty] at mount
  let h := FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  let mid := bank (state (SharedProbeTablesCm.input N n m A payload) true) [] []
  have projectRun := pairLink.subrun (tree mount flags)
    (m:=bank (Pair.setup (tape (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows)))
      [] [] (.bit true::flags)) [] []) (s:=mid) (fun _=>rfl) (fun _=>rfl) (by
        rintro (_|b) off
        · cases off
        · cases b <;> rfl)
  have installRun := pairLink.subrun (SharedProbeTablesCm.install_exec N n m A payload)
    (m:=mid) (s:=bank (state h true) [] []) (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|b) off
      · cases off
      · cases b <;> rfl)
  have wrapCall : Call wrapCode h (.pair (buffer h []) (.bit true)) 7 :=
    Call.body (((Within.literal.mk Within.arg).mk Within.literal).mono (by decide))
  have wrapped := pairLink.subrun (TreeIO.one wrapCall)
    (m:=bank (state h true) [] []) (s:=bank (waiting h []) [] [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|b) off; cases off; cases b <;> rfl)
  have next := Rational.Branch.choose_yes (D:=skip) (cond:=pass) rfl (installRun.seq wrapped)
  exact ⟨payload,_,record,((begin N n A _ flags).seq projectRun).seq next⟩

end WideProbeBookInitialFlagCm

#print axioms WideProbeBookInitialFlagCm.tree
#print axioms WideProbeBookInitialFlagCm.setup
