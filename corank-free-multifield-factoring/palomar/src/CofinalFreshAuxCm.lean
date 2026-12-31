/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExactAuxProbeInputCm
public import ExactAuxPlanMountCm
import all AuxiliaryFromPlanCm

public section

/-! Run the fresh auxiliary setup from the exact rates on the reached
saved plan. The decoded geometry, probe header and countdown are
shared with the physical setup engine. -/
noncomputable section
namespace CofinalFreshAuxCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection drawSub overlay overlay_at)
open BitYBaseCalls (Coefficients)

set_option maxRecDepth 32500
set_option maxHeartbeats 5100000

abbrev Plan := CofinalAuxInputCm.Plan
abbrev Numbers := ExactAuxProbeInputCm.Tape
abbrev Setup := FreshAuxSetupFromGeometryCm.Tape
abbrev Tape := Numbers ⊕ Setup

def bank (numbers : Store Numbers Cell) (setup : Store Setup Cell) : Store Tape Cell :=
  Sum.elim numbers setup

@[expose] def geometry : Numbers := .inl (.inl .geometry)

@[expose] def port : Setup → Tape
  | .inl (.inl (.inl .d)) => .inl geometry
  | .inl (.inl (.inr (.inr (some false)))) => .inl ExactAuxProbeInputCm.prepPort
  | .inl (.inl (.inr (.inr (some true)))) => .inl ExactAuxProbeInputCm.clockPort
  | i => .inr i

private def back : Tape → Option Setup
  | .inl (.inl (.inl .geometry)) => some (.inl (.inl (.inl .d)))
  | .inl (.inr (.inl .first)) => some (.inl (.inl (.inr (.inr (some false)))))
  | .inl (.inr (.inr ())) => some (.inl (.inl (.inr (.inr (some true)))))
  | .inr i => some i
  | _ => none

private theorem port_back (i : Setup) : back (port i) = some i := by
  rcases i with (((i | (_ | (_ | b))) | _) | _)
  · cases i <;> rfl
  · rfl
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl

private theorem port_inj : Function.Injective port := by
  intro i j same
  have mapped := congrArg back same
  rw [port_back, port_back] at mapped
  exact Option.some.inj mapped

private def setup := injection port port_inj
private def numbers := injection (J := Tape) Sum.inl (fun _ _ => Sum.inl.inj)
private def decode := injection (fun i => (.inl (.inl i) : Tape)) (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))

private def arm (_ : View Tape Cell) : Tape → Cmd Cell
  | .inr (.inl (.inl (.inl .flag))) => .push (.bit true)
  | _ => .stay

def prepare := ((decode.subcall AuxiliaryFromPlanCm.block).seq
  (numbers.subcall ExactAuxProbeInputCm.block)).seq (Order.Control.one arm)

def block := prepare.draw.seq (setup.drawSub FreshAuxSetupFromGeometryCm.block)

@[expose] def n (p : Plan) := ExactAuxProbeInputCm.degree p
@[expose] def height (p : Plan) := ExactAuxDegreeMountCm.height p.numeric
@[expose] def fields (p : Plan) := Stage3NumericMountCm.fields p.numeric
@[expose] def cutoff (p : Plan) := ExactAuxProbeInputCm.cutoff p
@[expose] def fuel (p : Plan) := ExactAuxProbeInputCm.fuel p

private def common (p : Plan) (j f : ℕ) : Store Setup Cell :=
  FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank (Compact.source p.N j f) (FreshSetupEntryCm.blank [] 0) [] [])
    (fun _ => [])

def initial (p : Plan) (j f : ℕ) :=
  bank (ExactAuxProbeInputCm.start (AuxiliaryFromPlanCm.start p)) (common p j f)

private def armed (p : Plan) (j f : ℕ) : Store Setup Cell :=
  FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank (Compact.setup (Compact.bin p.N) (Compact.bin j) (Compact.bin f) [] [] [.bit true])
      (FreshSetupEntryCm.blank [] 0) [] [])
    (fun _ => [])

def ready (p : Plan) (j f : ℕ) :=
  bank (ExactAuxProbeInputCm.after p (AuxiliaryFromPlanCm.finished p)) (armed p j f)

theorem numerals (p : Plan) (j f : ℕ) : ∃ fee, prepare.Exec (initial p j f) (ready p j f) fee := by
  let a := bank (ExactAuxProbeInputCm.start (AuxiliaryFromPlanCm.finished p)) (common p j f)
  let b := bank (ExactAuxProbeInputCm.after p (AuxiliaryFromPlanCm.finished p)) (common p j f)
  obtain ⟨_, read⟩ := AuxiliaryFromPlanCm.reached p
  have first := decode.subrun read (m := initial p j f) (s := a)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((i | (t | u)) | _) none
      · have impossible := none.symm.trans (decode.forward i (.inl (.inl i)) rfl)
        cases impossible
      · cases t <;> rfl
      · cases u; rfl
      · rfl)
  obtain ⟨_, clock⟩ := ExactAuxProbeInputCm.prepared p (AuxiliaryFromPlanCm.finished p) rfl
  have second := numbers.subrun clock (m := a) (s := b)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) none
      · have impossible := none.symm.trans (numbers.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have flag : (Order.Control.one arm).Exec b (ready p j f) 1 := by
    apply Order.Control.exec
    rintro (_ | (((i | _) | a) | _))
    · rfl
    · cases i <;> rfl
    · rfl
    · cases a <;> rfl
    · rfl
  exact ⟨_, (first.seq second).seq flag⟩

theorem connected (p : Plan) (j f : ℕ) :
    ∀ i, FreshAuxSetupFromGeometryCm.initial p.N j f (n p) (height p) (fields p) (cutoff p) (fuel p) i =
      ready p j f (port i) := by
  rintro (((c | (s | (_ | b))) | mid) | extra)
  · cases c <;> rfl
  · rfl
  · rfl
  · cases b <;> rfl
  · cases mid <;> rfl
  · rfl

theorem reached (p : Plan) (j f : ℕ) (w : Stream)
    (openFields : ∀ built, Coefficients p.N (n p) built → ∃ s bits price,
      FreshAuxProbeMountCm.block.Exec
        (FreshAuxProbeMountCm.start
          (SetupFromGeometryCm.readyBank p.N (n p) (height p) (fields p) (cutoff p) (fuel p) built))
        s bits price ∧ Draw.Covers w 0 bits) :
    ∃ (out : Store Tape Cell) (s : Store FreshAuxProbeMountCm.Tape Cell) (bits : List Bool) (work : ℕ),
      block.Exec (initial p j f) out bits work ∧ Draw.Covers w 0 bits ∧
      ∀ i, out (port (FreshAuxSetupFromGeometryCm.auxPort i)) = s i := by
  obtain ⟨f0, pre⟩ := numerals p j f
  obtain ⟨localOut, s, bits, f1, opened, fair, probes⟩ := FreshAuxSetupFromGeometryCm.reached
    p.N j f (n p) (height p) (fields p) (cutoff p) (fuel p) w openFields
  have live := drawSub setup port (fun _ => rfl) opened (connected p j f)
  exact ⟨_, s, bits, f0+1+f1,
    by simpa only [block, List.nil_append] using pre.draw.seq live,
    fair, fun i => (overlay_at setup (ready p j f) localOut (i := FreshAuxSetupFromGeometryCm.auxPort i) rfl).trans (probes i)⟩

end CofinalFreshAuxCm

#print axioms CofinalFreshAuxCm.reached
