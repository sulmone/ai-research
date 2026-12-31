/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedReaderFloorLevelCm
public import MainMarkedEarlySafeReaderStepCm
public import MainMarkedSafeReaderStepCm
public import MainMarkedCutDepthCm
public import MainMarkedIterationCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedCutRecurrenceCm
import all MainHybridLevelGapCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! Iterate the marked failure mass of the actual fixed Main reader
from an entered routed level to the paid terminal frame. -/
noncomputable section
namespace MainMarkedSafeReaderIterationCm

open Filter Finset Real IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open TenScreenSchedule (A_10 delta_10)
open AuxiliaryPrintedScales (height alphabet)
open Wave3GPrivateTenMainInputs (law degree)
open MainRetimedMarkedReserveCm (level plan)
open MainRetimedCutRecurrenceCm (base stop floor_eq)
open MainMarkedLateTotalErasureCm (children Key)
open MainMarkedReaderStepCm (readerBad total total_nonneg)
open MainMarkedSafeReaderStepCm (safeReaderBad)
open MainMarkedFloorReaderSeedCm (Matches)
open MainMarkedLateStepCm (own center)
open MainMarkedErasureExchangeCm (badNat)
open MainMarkedLateParentPaymentCm (loss)
open MainRoutedSchedule (levelBits)
open BitTape.Private.Entry (Setting)
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open private time_large from MainHybridLevelGapCm
open private stock_geometry from MainRetimedPlanRateCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 11700000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)  ≤  B) (floorLo : A_10  ≤  (B:ℝ)) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n k : ℕ}, n+2=degree N →
    let M := height delta_10 N
    (∀ p : ℕ,p.Prime → p ≤ rationalCutoff N → ¬p∣N) →
    (∀ p : ℕ,p.Prime → p ≤ alphabet delta_10 1000 N → ¬p∣N) →
    ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (family : BaseFamily N n M b) (big : 64 ≤ N.size) (env : 0 < envSize M)
      (a : PhysicalRootedLaw.Tape→Setting k N),
    let P := law N B big env
    let f := fun Q r=>family.form Q r
    (∀ j q, q∈children B N (level N B (j+1)) → 4 ≤ q ∧ ¬q∣N) →
    (∀ j l, l∈Ico (level N B (j+2)) (level N B (j+1)) →
      ∀ p∈CompleteBandMoment.band (2^l),2 < p ∧ LatePrivateCutoffs.units B N < p) →
    (∀ z∈P.support,Matches f z (a z)) →
    (∀ (h j : ℕ), h+j ≤ N.size.size+5 →
      let e := level N B (j+1)
      let e' := level N B (j+2)
      let kids := fun (q : Key B N e')=>safeReaderBad B a h (j+1) q.val
      e'≠base N B → ∀ z∈P.support,∀ p : ℕ,∀ s : ZMod p,p.Prime → 2^e' < p → p ≤ 2^e →
      marked z.1.1 z.1.2 (f z.1.1 z.1.2) s z.2 →
      readerBad B a (h+1) j p z.1.1 z.1.2 s z.2 →
      own (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) s z.2 ∨
      center (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) s/4 <
        loss B N e e' z.1.1 z.1.2 (f z.1.1 z.1.2) s z.2 (badNat kids z.1.1 z.1.2 z.2)) →
    ∀ j ≤ 5,total B P f a N.size.size j ≤ (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) := by
  have bp : 0 ≤ B := by
    have bl : (9508/10000:ℚ) ≤ B := (Rat.cast_le (K:=ℝ)).mp
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo)
    exact (by norm_num : (0:ℚ) ≤ 9508/10000).trans bl
  filter_upwards [MainMarkedSafeReaderStepCm.late rh grh lo hi,MainMarkedEarlySafeReaderStepCm.reached rh grh lo hi,
    MainMarkedReaderFloorLevelCm.seed rh grh floorLo hi,MainMarkedCutDepthCm.terminal bp hi,
    MainMarkedIterationCm.rate 18137 (by norm_num),IntegerInputScales.schedule 1,IntegerInputScales.geometry,
    time_large,stock_geometry,(InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 10] with
    N late early seed terminal recurrence sched geom large stock enough
  intro n k deg M rough floorRough b irr mon bd family big env a P f child parent same good j₀ j₀5
  let H₀ := N.size.size
  let depth := H₀-(j₀+1)
  let mass := fun t => total B P f a (H₀-t) (j₀+t)
  have Hbig : 10≤H₀ := enough
  have baseEq : level N B H₀=base N B := by
    change level N B (H₀-1+1)=Wave3GPrivateTenMainInputs.base N B at terminal
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ H₀),←floor_eq] at terminal
  have done : mass depth ≤ 0 := by
    unfold mass total
    have indices : j₀+depth+1=H₀ := by dsimp only [depth]; omega
    rw [indices,baseEq]
    simp [children,floor_eq,Wave3GMainRetimedStop.cutoff]
  have advance (t : ℕ) (ht : t<depth) :
      mass t ≤ (D N)^(-(11/4:ℝ)*IntegerInputScales.B N)+(D N)^(18137:ℝ)*mass (t+1) := by
    let j := j₀+t
    let h := H₀-(t+1)
    have slots : h+j ≤ N.size.size+5 := by dsimp only [h,j,H₀,depth] at *; omega
    have indices : j₀+(t+1)=j+1 := by dsimp only [j]; omega
    have fuel : H₀-t=h+1 := by dsimp only [h]; dsimp only [depth] at ht; omega
    unfold mass
    rw [indices,fuel]
    by_cases finished : level N B (j+2)=base N B
    · have floor : 6 ≤ j+1 := by
        by_contra! pre
        have before : j+2 ≤ 6 := by omega
        have bound : stop N ≤ level N B (j+2) := by
          unfold level
          rw [ite_eq_left before]
          exact stock.2.1.trans ((stock.2.2 _ before).1)
        rw [finished] at bound
        exact (not_le_of_gt (floor_lt_stop bp hi ((by decide : 100 ≤ 10000).trans large))) bound
      have cost := seed h j deg floor finished (fun q => (by have p := (child j q.val q.property).1; omega))
        floorRough irr mon bd family big env a (fun q z hz s _=>same z hz)
      have b1 : 1 ≤ IntegerInputScales.B N := sched.2.2.2.2.1
      have exp : (D N)^(-6*IntegerInputScales.B N+3) ≤ (D N)^(-(11/4:ℝ)*IntegerInputScales.B N) :=
        rpow_le_rpow_of_exponent_le geom.1 (by linarith only [b1])
      have cost0 := mul_nonneg (rpow_nonneg (zero_le_one.trans geom.1) 18137) (total_nonneg B P f a h (j+1))
      exact (cost.trans exp).trans (le_add_of_nonneg_right cost0)
    · by_cases later : 6 ≤ j+1
      · exact late h j deg later finished (fun q=>child (j+1) q.val q.property) (parent j) rough
          irr mon bd family big env a (good h j slots finished)
      · exact early h j deg (lt_of_not_ge later) (fun q=>child (j+1) q.val q.property)
          (parent j) rough irr mon bd family big env a (good h j slots finished)
  have result := recurrence mass depth (Nat.sub_le _ _) done advance 0 (Nat.zero_le _)
  simpa only [mass,Nat.sub_zero,Nat.add_zero,H₀] using result

end MainMarkedSafeReaderIterationCm

#print axioms MainMarkedSafeReaderIterationCm.reached
