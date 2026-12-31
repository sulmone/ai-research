/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSignedContextCm
public import ExactAuxJobListCm
public import ResidentTreeProjectionCm
import all ExactAuxJobCodecCm

public section

/-! Read the first exact numerical band bounds from the reached
job list and install them on the Main context input. -/
noncomputable section
namespace CofinalMainBoundsMountCm

open BitTape BitXCode
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection sub overlay overlay_at)
open CofinalMainSignedContextCm (boundsPort)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 130000

abbrev Core := CofinalMainSignedContextCm.Tape
abbrev Tape := Core ⊕ Unit

@[expose] def sourcePort : Tape := .inr ()
@[expose] def limitsPort : Tape := .inl boundsPort

@[expose] def port : ResidentTreeProjectionCm.Tape→Tape
  | .inl p => .inl (.inr (.inr p))
  | .inr false => sourcePort
  | .inr true => limitsPort

private theorem port_injective : Function.Injective port := by
  rintro (i|i) (j|j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl

def project := injection port port_injective

@[expose] def path : List Bool := [true,false,false]

def block := project.subcall (ResidentTreeProjectionCm.block path)

theorem first_bounds (q : Stage3NumericMountCm.Query) (head : ScaleBandJobCm.Spec)
    (rest : List ScaleBandJobCm.Spec) :
    RunBandPlanCm.follow path (ExactAuxJobListCm.output q (head::rest)) =
      BandLowerDependenciesCm.bounds (ExactAuxJobCodecCm.job q head).lower (ExactAuxJobCodecCm.job q head).upper := by
  rfl

theorem mounted (m : Store Tape Cell) (q : Stage3NumericMountCm.Query) (head : ScaleBandJobCm.Spec)
    (rest : List ScaleBandJobCm.Spec)
    (decoded : m sourcePort=tape (ExactAuxJobListCm.output q (head::rest)))
    (scratch : ∀ p : Pair.Port, m (port (.inl p))=[])
    (blank : m limitsPort=[]) :
    let tree := ExactAuxJobListCm.output q (head::rest)
    let j := ExactAuxJobCodecCm.job q head
    let after := ResidentTreeProjectionCm.bank RunBandPlanCm.emptyPair (tape tree)
      (tape (BandLowerDependenciesCm.bounds j.lower j.upper))
    let out := overlay project m after
    block.Exec m out (ResidentTreeProjectionCm.fee path tree) ∧
      out limitsPort=tape (BandLowerDependenciesCm.bounds j.lower j.upper) ∧ out sourcePort=m sourcePort := by
  intro tree j after out
  have run := ResidentTreeProjectionCm.run path tree
  rw [first_bounds q head rest] at run
  have wired := sub project port (fun _=>rfl) (m:=m) run (by
    rintro (p|p)
    · cases p <;> exact (scratch _).symm
    · cases p
      · exact decoded.symm
      · exact blank.symm)
  exact ⟨wired,overlay_at project _ _ (i:=.inr true) rfl,
    (overlay_at project _ _ (i:=.inr false) rfl).trans decoded.symm⟩

end CofinalMainBoundsMountCm

#print axioms CofinalMainBoundsMountCm.mounted
