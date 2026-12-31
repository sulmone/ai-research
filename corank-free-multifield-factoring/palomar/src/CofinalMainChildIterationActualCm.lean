/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainChildIterationJoinCm
public import MainMarkedExactReaderIterationCm

@[expose] public section

/-! Invoke the already checked safe parent classification at
every level before transferring the resulting marked incidence
bound to the actual source children. -/
noncomputable section
namespace CofinalMainChildIterationActualCm

open Filter Finset Real IntegerInputScales
open BitTape.Private.Entry (Setting)
open FifthIncoming (envSize)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (rationalCutoff)
open TenScreenSchedule (A_10 delta_10)
open AuxiliaryPrintedScales (alphabet)
open Wave3GPrivateTenMainInputs (law degree fieldHeight)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (level)
open MainMarkedLateTotalErasureCm (Key children)
open MainMarkedFloorReaderSeedCm (Matches)
open CofinalMainChildDeletionMomentCm (sampleMiss)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open scoped Classical Polynomial

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8300000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (lpp : LPPPointCountFibres) {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε)
    {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (floorLo : A_10≤(B:ℝ)) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n k : ℕ},n+2=degree N →
      (∀ p : ℕ,p.Prime → p ≤ rationalCutoff N → ¬p∣N) →
      (∀ p : ℕ,p.Prime → p ≤ alphabet delta_10 1000 N → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n (fieldHeight N) b) (large : 64 ≤ N.size)
        (env : 0<envSize (fieldHeight N)) (a : PhysicalRootedLaw.Tape→Setting k N)
        (recover : ℕ→ℕ→List (Option ℤ)→Option (Setting k N)),
      let L := law N B large env
      (∀ j q, q∈children B N (level N B (j+1)) → 4 ≤ q ∧ ¬q∣N) →
      (∀ j l, l∈Ico (level N B (j+2)) (level N B (j+1)) →
        ∀ p∈CompleteBandMoment.band (2^l),2<p ∧ LatePrivateCutoffs.units B N<p) →
      (∀ z∈L.support,Matches family.form z (a z)) →
      (∀ z∈L.support,∀ selected, recover z.1.1 z.1.2 z.2=some selected → selected=a z) →
      ∀ i : Fin 10,
        (∑ q : Key B N (levelBits N (route10 i+1)),
          PhysicalRootedLaw.count L (PhysicalRootedLaw.mark family.form)
            (fun z=>if sampleMiss B i recover q.val z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val)≤
          (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) := by
  filter_upwards [MainMarkedExactReaderIterationCm.reached rh grh lpp ep models low floorLo high,
    CofinalMainChildIterationJoinCm.bounded B] with N iteration transfer
  intro n k deg rough floorRough b irr mon bd family large env a recover L child parent resident same i
  have route : route10 i≤5 := by fin_cases i <;> decide
  exact transfer i n k large env family.form a recover same
    (iteration deg rough floorRough irr mon bd family large env a child parent resident (route10 i) route)

end CofinalMainChildIterationActualCm

#print axioms CofinalMainChildIterationActualCm.reached
