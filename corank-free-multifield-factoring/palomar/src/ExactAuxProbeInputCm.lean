/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryFromPlanCm
public import FreshAuxSetupFromGeometryCm

public section

/-! Lower the reached auxiliary probe packet to the live probe header
and physical countdown. The saved geometry and band plan stay resident. -/
noncomputable section
namespace ExactAuxProbeInputCm

open BitTape BitXCode
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 27000
set_option maxHeartbeats 3500000

abbrev Source := AuxiliaryFromPlanCm.Tape
abbrev Tape := Source ⊕ (Pair.Port ⊕ Unit)

@[expose] def bank (m : Store Source Cell) (p : Store Pair.Port Cell) (clock : List Cell) : Store Tape Cell :=
  Sum.elim m (Sum.elim p (fun _ => clock))

@[expose] def packetPort : Tape := .inl (.inl .probe)
@[expose] def prepPort : Tape := .inr (.inl .first)
@[expose] def clockPort : Tape := .inr (.inr ())

private def probePort : ProbePreparationPortsCm.Tape → Tape
  | .inl .x => packetPort
  | .inl i => .inr (.inl i)
  | .inr () => clockPort

private theorem probePort_inj : Function.Injective probePort := by
  rintro (i | i) (j | j) h
  · cases i <;> cases j <;> cases h; all_goals rfl
  · cases i <;> cases j <;> cases h
  · cases i; cases j <;> cases h
  · cases i; cases j; rfl

private def wire := injection probePort probePort_inj

def block := wire.subcall ProbePreparationPortsCm.block

@[expose] def degree (p : CofinalAuxInputCm.Plan) := Wave3GExactAuxDegree.degree p.N - 2
@[expose] def cutoff (_ : CofinalAuxInputCm.Plan) := 1
@[expose] def fuel (p : CofinalAuxInputCm.Plan) := FixedCompactProbeBudgetCm.fuel p.N

@[expose] def start (m : Store Source Cell) := bank m RunBandPlanCm.emptyPair []
@[expose] def afterNumbers (N d A clock : ℕ) (m : Store Source Cell) :=
  bank m (Pair.setup [] [] (ProbeBookEntryCm.inputPrefix N d A)
    (Compact.bin clock)) (Arena.tally clock)

@[expose] def after (p : CofinalAuxInputCm.Plan) (m : Store Source Cell) :=
  afterNumbers p.N (degree p) (cutoff p) (fuel p) m

theorem prepared_numbers (N d A clock : ℕ) (m : Store Source Cell)
    (actual : m (.inl .probe) = tape (ProbePreparationPortsCm.packet N d A clock)) :
    ∃ work, block.Exec (start m) (afterNumbers N d A clock m) work := by
  obtain ⟨work, reader⟩ := ProbePreparationPortsCm.exec N d A clock
  have packetEq : tape (ProbePreparationPortsCm.packet N d A clock) = m (.inl .probe) := actual.symm
  refine ⟨work, wire.subrun reader (m := start m) (s := afterNumbers N d A clock m) ?_ ?_ ?_⟩
  · rintro (i | u)
    · cases i <;> first | rfl | exact packetEq
    · cases u; rfl
  · rintro (i | u)
    · cases i <;> first | rfl | exact packetEq
    · cases u; rfl
  · rintro (_ | (i | u)) no
    · rfl
    · cases i with
      | x | arg => rfl
      | first =>
        have impossible := no.symm.trans (wire.forward (.inl .first) prepPort rfl)
        cases impossible
      | second =>
        have impossible := no.symm.trans (wire.forward (.inl .second) (.inr (.inl .second)) rfl)
        cases impossible
    · cases u
      have impossible := no.symm.trans (wire.forward (.inr ()) clockPort rfl)
      cases impossible

theorem prepared (p : CofinalAuxInputCm.Plan) (m : Store Source Cell)
    (actual : m (.inl .probe) = tape (CofinalAuxInputCm.output p).right) :
    ∃ work, block.Exec (start m) (after p m) work :=
  prepared_numbers p.N (degree p) (cutoff p) (fuel p) m actual

end ExactAuxProbeInputCm

#print axioms ExactAuxProbeInputCm.prepared
