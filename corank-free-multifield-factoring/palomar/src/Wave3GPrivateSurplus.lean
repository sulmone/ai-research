/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LatePrivateQuotaFromColumns
public import BitPrivateInitializedSlot
public import BitScreenPrice
public import CoppersmithUnaryPeeling
import all LatePrivateQuotaFromColumns
import all BitPrivateInitializedSlot
import all BitScreenPrice

@[expose] public section

noncomputable section
namespace Wave3GPrivateSurplus

open Filter Real Finset IntegerInputScales FifthWindowCase NativeMixedLedger
open FifthOwnRationalPopulation (timeTop)
open PhysicalColumnAllowance (metadata)
open LateAuxiliarySchedule (base reserve)
open MainPrivateQuotaRun MainPrivateEpochSuccess MainPrivateStoppedClassLaw MainPrivateStoppedDriver
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open MainRoutedSchedule (Tagged)
open scoped Classical Topology

/-- The constant increase of the row target is paid with half of the
existing metadata reserve. The field and its screen counters stay fixed. -/
theorem expanded_page_price {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ (count : ℕ) (F : Family N count),
    count≤N.size → (∀j,2*(F.level j+2)≤N.size) →
    (∀j i,((F.proposal j).form i).natAbs≤N) →
    (∀j,F.bad j=NativeProbeParameters.bad (F.proposal j)) →
    (∀j,F.probeCount j=NativeProbePrintedBudget.printedCount N.size
      (F.level j+2) (NativeProbeParameters.H (F.proposal j))) →
    0<4*LatePrivateColumnBudget.pages F k ∧
      (4*(LatePrivateColumnBudget.pages F k:ℝ))≤exp ((base k+reserve k/16)*H N) := by
  have ζ := LatePrivateCutoffs.zetaPos k
  have half : 0<reserve k/32 := by positivity
  filter_upwards [LatePrivateColumnBudget.sized (by omega : 12≤k) 10 _ half,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    timeTop.eventually_ge_atTop (log 4/(reserve k/32))] with N pages big space
  intro n F slots degrees height bad probes
  have old := pages n F (NativeProbeActualMetadata.actual_from_height F big slots degrees height bad probes)
  have four : 4≤exp ((reserve k/32)*H N) := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<4)).mp
    have h := (div_le_iff₀ half).mp space
    simpa only [mul_comm] using h
  refine ⟨Nat.mul_pos (by decide) (LatePrivateColumnBudget.positive F k),?_⟩
  have enlarged := mul_le_mul four old (Nat.cast_nonneg _) (exp_pos _).le
  rwa [←exp_add,show reserve k/32*H N+(base k+reserve k/32)*H N=(base k+reserve k/16)*H N by ring]
    at enlarged

theorem physical_caps32 {k N : ℕ} (pos : 0<N) (columns : ℕ) :
    32*columns≤(BitPrivateInitializedSlot.caps k N (4*columns)).rows := by
  rw [BitPrivateInitializedSlot.caps_eq pos]
  change 32*columns≤2^Nat.clog 2 (8*(4*columns))
  rw [show 32*columns=8*(4*columns) by ring]
  exact Nat.le_pow_clog (by decide) _

/-- The physical private class-array law supports a 32-fold row
surplus for the stock five-screen profile, with exactly its existing
coverage and committed-history premise. -/
theorem actual_rows32 {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
    ∀u v : ℕ, ∀[Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) (b : ℕ) (hK : cap (u*v)≤2^b)
      (S : Finset (Reduced (u*v))) (count : ℕ) (F : Family (u*v) count),
      count≤N.size → (∀j,2*(F.level j+2)≤N.size) →
      (∀j i,((F.proposal j).form i).natAbs≤N) →
      (∀j,F.bad j=NativeProbeParameters.bad (F.proposal j)) →
      (∀j,F.probeCount j=NativeProbePrintedBudget.printedCount N.size
        (F.level j+2) (NativeProbeParameters.H (F.proposal j))) →
      ¬MainPhysicalPrivateQuota.misses positive hK S (reserve k/32) →
      let pages := LatePrivateColumnBudget.pages F k
      let C := BitPrivateInitializedSlot.caps k (u*v) (4*pages)
      32*pages≤C.rows ∧ ∀ {W : Type} (tapes : PublicTapes u v W) (I : Classes u v), GoodShared S I →
        1-(LatePrivateQuota.error k N+physicalEventMass hK (fun t : Fin (LatePrivateCutoffs.raw k (u*v))→Classes u v =>
          ¬GoodTape tapes (covered S) (endpointClasses I t) [])) ≤
        physicalEventMass hK (fun t=>profitable
          (recorded (LatePrivateCutoffs.raw k (u*v)) C tapes I (endpointClasses I t)).result) := by
  filter_upwards [LatePrivateQuota.native late rh grh,expanded_page_price late,MainRoutedSchedule.windowBounds]
    with N quota columns bounds
  intro odd rough u v hu hv eq b hK S count F slots degrees heights bad probes fit pages C
  subst N
  obtain ⟨positivePages,price⟩ := columns count F slots degrees heights bad probes
  have exactCap : C=LatePrivateCutoffs.caps k (u*v) (4*pages) := BitPrivateInitializedSlot.caps_eq positive k _
  refine ⟨physical_caps32 positive pages,?_⟩
  intro W tapes I good
  rw [exactCap]
  obtain ⟨room,err⟩ := quota odd rough u v rfl b hK S (4*pages) positivePages
    (by exact_mod_cast price) fit I good
  have targetBound (j : Fin 5) p (h : Tagged (u*v) j p) :
      p≤MainPrivateScreenReports.cutoff (u*v) j :=
    MainPrivateScreenRepresented.bound_cutoff (fun i s b=>(bounds i s b).2) h
  exact (sub_le_sub_left (add_le_add_left err _) 1).trans
    (LatePrivateQuota.reached hK S (4*pages) tapes I targetBound room)

/-- The compiled stock private algebraic cutoff is eventually higher
than the near-optimal Coppersmith cutoff. -/
theorem stock_cutoff_above {k : ℕ} (late : 15≤k) {B δ : ℝ}
    (bp : 0<B) (Btop : B≤24/25) (dp : 0<δ) :
    ∀ᶠ N : ℕ in atTop, AuxiliaryPrintedScales.alphabet δ B N<LatePrivateCutoffs.base k N := by
  have strict : B<base k := by
    have h := (NativeLateMainSchedule.tightBase late).1
    change (96149971/100000000:ℝ)≤base k at h
    linarith only [h,Btop]
  filter_upwards [
    (AuxiliaryPrintedScales.alphabetScale δ B dp bp).eventually_lt
      (LateAuxiliarySchedule.physicalFamily (by omega : 12≤k)).2.2 strict,
    timeTop.eventually_gt_atTop 0] with N rates Hp
  rw [LatePrivateCutoffs.base_eq]
  have xpos : (0:ℝ)<AuxiliaryPrintedScales.alphabet δ B N :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ypos : (0:ℝ)<LateAuxiliarySchedule.baseCut k N := by
    exact Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact_mod_cast (log_lt_log_iff xpos ypos).mp ((div_lt_div_iff_of_pos_right Hp).mp rates)

end Wave3GPrivateSurplus

#print axioms Wave3GPrivateSurplus.physical_caps32
#print axioms Wave3GPrivateSurplus.actual_rows32
#print axioms Wave3GPrivateSurplus.stock_cutoff_above
