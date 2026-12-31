/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainMeasuredMaskCm
public import CofinalReachedMainSourceCm
public import MainUnmarkedSecondMomentActualCm

@[expose] public section

/-! Charge erasure at the same reference, field and child labels as the
checked unmarked Main moment. -/
noncomputable section
namespace CofinalMainActualMomentMaskCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff reference)
open FifthWindowCase (topBits)
open Wave3GMainRetimedIncidence (rawLoss)
open Wave3GPrivateTenMainInputs (law fieldHeight degree width)
open MainRetimedCutRecurrenceCm (base)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenCentered (bands)
open MainMarkedLateTotalErasureCm (Key)
open MainUnmarkedCoefficientPairCm (anchorRef)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8300000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (low : (9508/10000:ℝ)≤B) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) (s n : ℕ),s∈bands N i →
      let e := levelBits N (route10 i)
      let e' := levelBits N (route10 i+1)
      let P := 2^(s-1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      let τ := fun p=>reference y M V p * anchorRef B N n e e'
      n+2=degree N → base N B≤e → y≤P →
      ∀ (large : 64≤N.size) (env : 0<envSize M) {g : Polynomial (ZMod 2)}
        (family : BaseFamily N n M g), Irreducible g → g.Monic → g.natDegree=n+2 →
        (∀ p∈sourcePrimes P,N.Coprime p) →
        (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
        (∀ q : Key B N e',2<q.val ∧ ¬q.val∣N) →
        (∀ p∈sourcePrimes P,0≤τ p) →
        (∀ Q∈fieldPrimes M,∀ r∈offsets M,FieldIncidences.evaluation (family.form Q r) (r,Q)=(N:ℤ)) →
        ∀ bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop,
        let L := law N B large env
        (∑ q : Key B N e',PhysicalRootedLaw.count L (PhysicalRootedLaw.mark family.form)
          (fun z=>if bad q z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val)≤
          (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
        L.mean (fun z=>rawLoss (fun q : Key B N e'=>q.val) bad n y (2^e') M V P
          z.1.1 z.1.2 τ (family.form z.1.1 z.1.2) z.2)≤(D N)^(-IntegerInputScales.B N) := by
  filter_upwards [CofinalMainMeasuredMaskCm.priced 300608,MainUnmarkedSecondMomentActualCm.reached rh grh low high,
    MainMarkedEarlyLevelCm.geometry high,CofinalReachedMainSourceCm.field_above_top]
    with N charged moment geometry fieldBound
  intro i s n hs e e' P M V y τ deg baseFit yP large env g family irr monic binary cop rough child τ0 anchor bad L harmonic
  have route : route10 i < 6 := by fin_cases i <;> decide
  obtain ⟨eq,eq',down,top,room,_,_,_,_,_,_⟩ := geometry (route10 i) route
  change MainRetimedMarkedReserveCm.level N B (route10 i)=e at eq
  change MainRetimedMarkedReserveCm.level N B (route10 i+1)=e' at eq'
  rw [eq,eq'] at down
  rw [eq] at top
  rw [eq,eq'] at room
  have horizon : e'≤topBits N := down.trans top
  have qcap (q : Key B N e') : q.val≤2^e' := (mem_Ioc.mp (mem_filter.mp q.property).1).2
  have qbase (q : Key B N e') : LatePrivateCutoffs.units B N<q.val := (mem_Ioc.mp (mem_filter.mp q.property).1).1
  apply charged horizon τ large env deg.symm yP
    (fun Q hQ q=>((qcap q).trans (Nat.pow_le_pow_right (by decide) horizon)).trans_lt (fieldBound Q hQ))
    (fun q=>(qcap q).trans room) (fun q=>(child q).2) τ0 family.form anchor bad _ harmonic
  intro q
  exact moment i s n q.val hs deg baseFit (child q).1 (qbase q) (qcap q) large env family
    irr monic binary cop rough

end CofinalMainActualMomentMaskCm

#print axioms CofinalMainActualMomentMaskCm.reached
