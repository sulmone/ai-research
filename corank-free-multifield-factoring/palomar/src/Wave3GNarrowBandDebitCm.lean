/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripCensoredLawCm
public import NarrowNativeShellGroupedCm
public import CofinalIdealNarrowLossCm
public import Wave3GAuxiliaryLossCm
public import Wave3GSetupLossCm

@[expose] public section

noncomputable section
namespace Wave3GNarrowBandDebitCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8800000

open Filter Real
open FairStoppedSuffix (Reader)
open PrivateVirtualUniform (indicator)
open scoped Classical

/-! ## 1. Eventual per-band Narrow miss bound `≤ 1 / 480` -/

theorem band_exponential_480 {N width : ℕ} (r : Reader (CofinalIdealNarrowLossCm.Receipt width))
    (targets : List ℕ) (rate amplification : ℝ) (hlt : rate < amplification)
    (card : (targets.toFinset.card : ℝ) ≤ Real.exp (rate * IntegerInputScales.H N))
    (paid : ∀ p ∈ targets,
      r.mean (fun o => indicator (¬ CofinalIdealNarrowLossCm.shell o p)) ≤
        Real.exp (-(amplification * IntegerInputScales.H N)))
    (large : Real.log 480 / (amplification - rate) ≤ IntegerInputScales.H N) :
    r.mean (fun o => indicator (CofinalIdealNarrowLossCm.miss targets o)) ≤ (1 / 480 : ℝ) := by
  have hband := CofinalIdealNarrowLossCm.band_exponential r targets rate amplification card paid
  refine hband.trans ?_
  have hpos : 0 < amplification - rate := sub_pos.mpr hlt
  have hmul : Real.log 480 ≤ (amplification - rate) * IntegerInputScales.H N := by
    have h := (div_le_iff₀ hpos).mp large
    linarith
  have hexp : Real.exp (-((amplification - rate) * IntegerInputScales.H N)) ≤
      Real.exp (-(Real.log 480)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hval : Real.exp (-(Real.log 480)) = (1 / 480 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 480)]
    norm_num
  exact hexp.trans_eq hval

theorem band_exponential_480_eventually (rate amplification : ℝ) (hlt : rate < amplification) :
    ∀ᶠ N : ℕ in atTop, ∀ {width : ℕ}
      (r : Reader (CofinalIdealNarrowLossCm.Receipt width)) (targets : List ℕ),
      (targets.toFinset.card : ℝ) ≤ Real.exp (rate * IntegerInputScales.H N) →
      (∀ p ∈ targets,
        r.mean (fun o => indicator (¬ CofinalIdealNarrowLossCm.shell o p)) ≤
          Real.exp (-(amplification * IntegerInputScales.H N))) →
      r.mean (fun o => indicator (CofinalIdealNarrowLossCm.miss targets o)) ≤ (1 / 480 : ℝ) := by
  filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop
      (Real.log 480 / (amplification - rate))] with N large
  intro width r targets card paid
  exact band_exponential_480 r targets rate amplification hlt card paid large

/-! ## 2. Single peeling step grouped miss bound -/

theorem single_peeling_step_grouped_miss
    (rh : RiemannHypothesis)
    {η : ℚ} {B margin : ℝ} {s : CoppersmithUnaryPeeling.PeelingStepR}
    (mp : 0 < margin) (ηp : 0 < (η : ℝ))
    (lifting : Coppersmith.eta_copp - 3 * margin / 8 ≤ (η : ℝ))
    (close : Coppersmith.b_copp < B) (Bcap : B ≤ 24 / 25) (incoming : B ≤ s.pLo)
    (width : s.pHi - s.pLo ≤ margin / 8)
    (valid : CoppersmithUnaryPeeling.PeelingStepValidAt B Coppersmith.kappa_u
      Coppersmith.eta_copp margin s)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n p : ℕ) (bits : 0 < N.size)
      (_correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
      (room : 0 < FifthIncoming.envSize (AuxiliaryPrintedScales.height Coppersmith.kappa_u N))
      (good : GroupedAuxFairCm.Address → Prop)
      (source even odd : GroupedAuxFairCm.Address →
        NarrowGroupedStripCensoredLawCm.Replies)
      (test : GroupedAuxFairCm.Address →
        GroupedAuxFairCm.Coefficients → Prop),
      let M := AuxiliaryPrintedScales.height Coppersmith.kappa_u N
      let P := PhysicalUnmarkedLaw.rational M room
      AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u s.pLo N ≤ p →
      p ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u s.pHi N →
      (∀ a ∈ P.support,
        NarrowGroupedStripCensoredLawCm.accepted (source a) ≤
          NarrowScheduledCapsCm.sourceCount B s.pLo s.pHi N p a) →
      (∀ a ∈ P.support,
        NarrowGroupedStripCensoredLawCm.accepted (even a) ≤
          NarrowScheduledCapsCm.bulkCount B s.pLo N a) →
      (∀ a ∈ P.support,
        NarrowGroupedStripCensoredLawCm.accepted (odd a) ≤
          NarrowScheduledCapsCm.bulkCount B s.pLo N a) →
      (1 / 2 : ℝ) ≤ P.prob good →
      P.prob (fun a => ¬ IsUnit (a.1 : ZMod N)) ≤ 1 / 8 →
      (1 / 2 : ℝ) ≤ PhysicalRationalEpochTape.live M N.size →
      (∀ a ∈ P.support, good a →
        Real.exp (-((Coppersmith.eta_copp - margin / 2) * IntegerInputScales.H N)) ≤
          (SharedRootDrawCm.coefficientLaw N n bits).prob (test a)) →
      (FreshAuxPaidPoolCm.pool
          (GroupedAuxFairCm.group N M n (LatePrivateCutoffs.units η N)) (8 * N.size)).mean
        (fun gs => if ∀ g ∈ gs, ¬ GroupedAuxFairCm.hit test g then (1 : ℝ) else 0) ≤
        Real.exp (-(K * IntegerInputScales.H N)) :=
  NarrowGroupedStripCensoredLawCm.band rh mp ηp lifting close Bcap incoming width valid K

/-! ## 3. Multi-band Narrow bound `≤ 1 / 20` -/

theorem multi_band_narrow_20 (m : ℕ) (hm : m ≤ 24)
    (rs : Fin m → FairStoppedSuffix.Reader Bool)
    (hbound : ∀ i, (rs i).mean (fun b => indicator (b = true)) ≤ (1 / 480 : ℝ)) :
    (Wave3GAuxiliaryLossCm.anyBandMiss m rs).mean (fun b => indicator (b = true)) ≤
      (1 / 20 : ℝ) := by
  have hmean := Wave3GAuxiliaryLossCm.anyBandMiss_mean m rs (1 / 480 : ℝ)
    (by norm_num) hbound
  refine hmean.trans ?_
  have hmcast : (m : ℝ) ≤ 24 := by exact_mod_cast hm
  have hmul : (m : ℝ) * (1 / 480 : ℝ) ≤ 24 * (1 / 480 : ℝ) :=
    mul_le_mul_of_nonneg_right hmcast (by norm_num)
  linarith

theorem multi_band_narrow_20_seeded
    {E A : Type} [Fintype E] [Nonempty E] {n fuel m : ℕ} (hm : m ≤ 24)
    (before : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (rs : E × (Fin n → E) → A → Fin m → FairStoppedSuffix.Reader Bool)
    (admitA : E × (Fin n → E) → A → Prop)
    (admit narrowFault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (beforeFits : ∀ y, (before y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((before y).bind fun a => (Wave3GAuxiliaryLossCm.anyBandMiss m (rs y a)).bind fun b =>
        .done (admitA y a ∧ (b = true))).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (before (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCover : ∀ x, admit x → narrowFault x →
      CofinalIdealWinningFloorCm.readEvent
        ((before (x.1, x.2.1)).bind fun a => (Wave3GAuxiliaryLossCm.anyBandMiss m (rs (x.1, x.2.1) a)).bind fun b =>
          .done (admitA (x.1, x.2.1) a ∧ (b = true)))
        (fun p => p) (List.ofFn x.2.2))
    (hbound : ∀ y a, admitA y a → ∀ i, (rs y a i).mean (fun b => indicator (b = true)) ≤ (1 / 480 : ℝ)) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ narrowFault x) ≤
      (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit :=
  Wave3GSetupLossCm.conditional_stage_seeded
    before
    (fun y a => Wave3GAuxiliaryLossCm.anyBandMiss m (rs y a))
    admitA
    (fun _ _ b => b = true)
    admit narrowFault
    (1 / 20 : ℝ) (by norm_num)
    beforeFits combinedFits admitCover faultCover
    (fun y a ha => multi_band_narrow_20 m hm (rs y a) (hbound y a ha))

end Wave3GNarrowBandDebitCm

#print axioms Wave3GNarrowBandDebitCm.band_exponential_480
#print axioms Wave3GNarrowBandDebitCm.band_exponential_480_eventually
#print axioms Wave3GNarrowBandDebitCm.single_peeling_step_grouped_miss
#print axioms Wave3GNarrowBandDebitCm.multi_band_narrow_20
#print axioms Wave3GNarrowBandDebitCm.multi_band_narrow_20_seeded
