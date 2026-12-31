/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteCascadePhaseClosedCm
public import Wave3GConcreteCascadeCleanBridgeCm
public import Wave3GConcreteAdmittedUnpackCm
public import CofinalPrivateOversampleEligibleCm
public import CofinalOversampleMainTrimCm
public import Wave3GConcretePrivCapCm
public import Wave3GOversampleCleanAdmissionCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteCascadeWiringCm

open Filter Real IntegerInputScales
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open KalaiCompositeRow (Classes canonical)
open PrivateVirtualUniform (prob)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000

/-! ### 1. The concrete cascade fault predicate -/

def cascadeBad {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {Bpriv ζp : ℚ} {k before fresh : ℕ} {A : Type}
    (pfx : KalaiCompositeRow.Classes u v ×
      (Fin (raw (u * v) Bpriv ζp) → KalaiCompositeRow.Classes u v) →
      FairStoppedSuffix.Reader A)
    (jobOf : KalaiCompositeRow.Classes u v ×
      (Fin (raw (u * v) Bpriv ζp) → KalaiCompositeRow.Classes u v) →
      A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (raw (u * v) Bpriv ζp) (before + fresh)) : Prop :=
  Wave3GConcreteCascadePhaseClosedCm.cascadeFaultOf rh cg pfx jobOf x

/-! ### 2. The concrete room-level eventual probability bound -/

theorem cascadeBad_room_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
              margin k odd pos)
            {A : Type}
            (pfx : KalaiCompositeRow.Classes u v ×
              (Fin (raw (u * v) (B privateRates) (ζ privateRates)) →
                KalaiCompositeRow.Classes u v) →
              FairStoppedSuffix.Reader A)
            (jobOf : KalaiCompositeRow.Classes u v ×
              (Fin (raw (u * v) (B privateRates) (ζ privateRates)) →
                KalaiCompositeRow.Classes u v) →
              A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)),
            (∀ (I : KalaiClassLaw.Reduced (u * v))
              (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) →
                KalaiClassLaw.Reduced (u * v)),
              (CofinalPrivateScreenDebitCm.missing rh
                (Link1AcceptedClosure.production_character_grh grh) I draws).depth ≤
                s.toAdmitted.before) →
            (∀ y, ((pfx y).bind fun a =>
              (Wave3GConcreteCascadePhaseClosedCm.eligibleJobFailed (jobOf y a)).bind
                fun b => .done (b = true)).depth ≤
                s.toAdmitted.before + s.toAdmitted.fresh) →
            (∀ y a j, jobOf y a = some j →
              Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded j) →
            PrivateVirtualUniform.prob
              (fun x => CofinalPrivateOversampleAdmissionCm.admitted rh
                  (Link1AcceptedClosure.production_character_grh grh)
                  (B privateRates) (ζ privateRates)
                  s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask x ∧
                cascadeBad rh (Link1AcceptedClosure.production_character_grh grh)
                  pfx jobOf x) ≤
              Wave3GConstantBatch.phasePrice .cascade *
                PrivateVirtualUniform.prob
                  (CofinalPrivateOversampleAdmissionCm.admitted rh
                    (Link1AcceptedClosure.production_character_grh grh)
                    (B privateRates) (ζ privateRates)
                    s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  have hZpriv : ζ privateRates = value privateRates.slack := rfl
  have hzSmall' : (ζ privateRates : ℝ) ≤ 1 / 4000 := by
    rw [hZpriv, privateSlack]; exact zSmall
  have hprivCap : (B privateRates : ℝ) < 1 :=
    Wave3GConcretePrivCapCm.privCap_lt_one privateRates z k zp hclock
  obtain ⟨hlow, hfloorLo, hhigh, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hBpos : (0 : ℝ) < B privateRates := hbp
  have hZpos : (0 : ℝ) < ζ privateRates := hzp
  have hrawSmall : (rawRate (B privateRates) (ζ privateRates) : ℝ) < 3 := by
    unfold rawRate
    have h1 : (B privateRates : ℝ) < 1 := hprivCap
    have h2 : (ζ privateRates : ℝ) ≤ 1 / 4000 := hzSmall'
    have h3 : (10 * (92 / 1155) : ℚ) = 920 / 1155 := by norm_num
    have h5 : ((ζ privateRates / 4 : ℚ) : ℝ) ≤ 1 / 16000 := by
      have : ((ζ privateRates / 4 : ℚ) : ℝ) = (ζ privateRates : ℝ) / 4 := by push_cast; ring
      rw [this]
      linarith
    have h8 : ((B privateRates + 10 * (92 / 1155) + ζ privateRates / 4 : ℚ) : ℝ) =
        (B privateRates : ℝ) + (10 * (92 / 1155) : ℚ) + (ζ privateRates / 4 : ℚ) := by
      push_cast; ring
    rw [h8, h3]
    push_cast
    linarith
  filter_upwards [Wave3GConcreteCascadePhaseClosedCm.cascade_unconditional_eventual
    rh cg hBpos hZpos hzSmall' hrawSmall] with N hN
  intro valid odd rough u v hu hv hN' oddN pos s A pfx jobOf hmissDepth hpfxDepth hpaid
  subst hN'
  let _ : NeZero (u * v) := ⟨pos.ne'⟩
  have hfloor := s.toAdmitted.admitFloor
  have h := hN u v rfl (k := k) (before := s.toAdmitted.before)
    (fresh := s.toAdmitted.fresh) (A := A) pfx jobOf
    (CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask)
    hmissDepth hpfxDepth hpaid hfloor
  simpa [cascadeBad] using h

/-! ### 3. The deterministic unpacking bridge from `not_cascadeFaultOf_unpack` -/

theorem cascadeBad_deterministic_unpack
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (pos : 0 < u * v)
    {Bpriv ζp : ℚ} {k before fresh : ℕ} {A : Type}
    (mask : List Bool → Wave3GPrivateTenMask.Mask (u * v))
    (pfx : KalaiCompositeRow.Classes u v ×
      (Fin (raw (u * v) Bpriv ζp) → KalaiCompositeRow.Classes u v) →
      FairStoppedSuffix.Reader A)
    (jobOf : KalaiCompositeRow.Classes u v ×
      (Fin (raw (u * v) Bpriv ζp) → KalaiCompositeRow.Classes u v) →
      A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (raw (u * v) Bpriv ζp) (before + fresh))
    (hnot : ¬ cascadeBad rh cg pfx jobOf x)
    (hmissDepth : (CofinalPrivateScreenDebitCm.missing rh cg
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))).depth ≤ before + fresh)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hcomp : (CofinalIdealPrivatePrefixCm.screens rh cg
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (hupper : CofinalPrivateFullQuotaOversampleCm.predicted
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)) ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) Bpriv ζp)
    (a : A) (mid : List Bool)
    (hpfx : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid))
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (hjob : jobOf (x.1, x.2.1) a = some job)
    (rs : List BitXCode.T) (rest : List Bool)
    (hread : job.reader.read mid = some (rs, rest)) :
    (hA.rows.take (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) Bpriv ζp) = hA.rows ∧
      CofinalPrivateScreenCaptureCm.count (mask (afterA.take fresh))
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)) ≤
        CofinalPrivateOversampleEligibleCm.tally (mask (afterA.take fresh)) hA.rows) ∧
    CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs = 0 :=
  Wave3GConcreteCascadePhaseClosedCm.not_cascadeFaultOf_unpack
    rh cg pos (mask (afterA.take fresh)) pfx jobOf x hnot hmissDepth
    hA afterA hcomp hupper a mid hpfx job hjob rs rest hread

end Wave3GConcreteCascadeWiringCm

#print axioms Wave3GConcreteCascadeWiringCm.cascadeBad
#print axioms Wave3GConcreteCascadeWiringCm.cascadeBad_room_eventual
#print axioms Wave3GConcreteCascadeWiringCm.cascadeBad_deterministic_unpack
