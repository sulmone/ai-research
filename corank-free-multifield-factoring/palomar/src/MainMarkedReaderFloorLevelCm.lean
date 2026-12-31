/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedFloorReaderSeedCm
public import MainMarkedReaderStepCm
import all MainMarkedLevelGeometryCm
import all MainRetimedCutRecurrenceCm
import all MainHybridLevelGapCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! The terminal active level of the actual reader supplies the
initial measured failure mass for the marked Main recursion. -/
noncomputable section
namespace MainMarkedReaderFloorLevelCm

open Filter Finset Real IntegerInputScales
open FifthIncoming FifthIncomingPublic
open TenScreenSchedule (A_10 delta_10)
open AuxiliaryPrintedScales (height alphabet)
open Wave3GPrivateTenMainInputs (law degree)
open MainRetimedMarkedReserveCm (level plan step)
open MainRetimedCutRecurrenceCm (base stop floor_eq terminal_parent_scale)
open MainMarkedLateTotalErasureCm (children Key)
open MainMarkedReaderStepCm (total label readerBad)
open MainMarkedFloorReaderSeedCm (Matches)
open BitTape.Private.Entry (Setting)
open MainRoutedSchedule (levelBits)
open private later_step from MainMarkedLevelGeometryCm
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open private time_large from MainHybridLevelGapCm
open private stock_geometry from MainRetimedPlanRateCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 7900000

theorem seed (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : A_10  ≤  (B:ℝ)) (bhi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n k : ℕ} (h j : ℕ),
      let e := level N B (j+1)
      let e' := level N B (j+2)
      let M := height delta_10 N
      let y := alphabet delta_10 1000 N
      n+2=degree N → 6 ≤ j+1 → e'=base N B →
      (∀ q : Key B N e,2 < q.val) →
      (∀ p : ℕ,p.Prime → p ≤ y → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64 ≤ N.size) (env : 0 < envSize M)
        (a : PhysicalRootedLaw.Tape→Setting k N),
      let P := law N B big env
      let f := fun Q r=>family.form Q r
      (∀ q : Key B N e,∀ z∈P.support,∀ s : ZMod q.val,PhysicalRootedLaw.mark f z s → Matches f z (a z)) →
      total B P f a (h+1) j ≤ (D N)^(-6*IntegerInputScales.B N+3) := by
  have bo : 0 ≤ B := by exact_mod_cast (show (0:ℝ) ≤ B by norm_num [A_10] at blo; linarith only [blo])
  have br : (B:ℝ) ≤ 24/25 := by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr bhi
  filter_upwards [MainMarkedFloorReaderSeedCm.seed rh grh blo br,terminal_parent_scale,time_large,stock_geometry,
    MainMarkedHarmonicCm.rate,geometry] with N floor scale large stock harmonic ambient
  intro n k h j e e' M y deg j6 terminal q2 rough b irr mon bd family big env a P f exact
  have R : base N B < stop N := floor_lt_stop bo bhi ((by decide : 100 ≤ 10000).trans large)
  have activeFloor : e ≤ stop N := by
    by_contra! late
    have eq : e'=step N B e (BitPrivateNumberSchedule.high N e) := later_step j6
    rw [eq,step,ite_eq_right (not_le_of_gt late)] at terminal
    exact (not_le_of_gt R) ((le_max_left _ _).trans_eq terminal)
  have top : e ≤ FifthWindowCase.topBits N := activeFloor.trans (stock.2.1.trans (stock.2.2 0 (by decide)).1)
  let S := children B N e
  have limit (q : Key B N e) :=
    have qr := mem_Ioc.mp (mem_filter.mp q.property).1
    have q0 : 0 < (q.val:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans (q2 q))
    have qi : q.val ≤ 2^stop N := qr.2.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) activeFloor)
    have qLog : log (q.val:ℝ) ≤ (97/100:ℝ)*H N :=
      (log_le_iff_le_exp q0).mpr ((Nat.cast_le.mpr qi).trans scale)
    have cut : 2^((plan N B).level (j+1)).frame.cut < q.val := by
      change 2^e' < q.val
      rw [terminal,floor_eq,Wave3GMainRetimedStop.cutoff]
      exact qr.1
    have done : ((plan N B).cut (j+1)).next=(plan N B).schedule.terminal := by
      change e'=Wave3GPrivateTenMainInputs.base N B
      rw [terminal,floor_eq]
    floor deg (q2 q) qr.1 qLog rough irr mon bd family big env (plan N B) h j a rfl qr.2 cut done (exact q)
  have labelCap (q : Key B N e) : label P f (readerBad B a (h+1) j q.val) ≤ 
      (D N)^(-6*IntegerInputScales.B N)/q.val := by
    unfold label
    rw [dite_eq_left ((mem_filter.mp q.property).2)]
    exact div_le_div_of_nonneg_right (limit q) (Nat.cast_nonneg _)
  have bound : (∑p∈S,label P f (readerBad B a (h+1) j p)) ≤ ∑p∈S,(D N)^(-6*IntegerInputScales.B N)/p :=
    sum_le_sum (fun p hp=>labelCap ⟨p,hp⟩)
  have logCharge := harmonic e top S (fun p hp => mem_Icc.mpr
    ⟨(mem_filter.mp hp).2.pos,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
  change (∑p∈S,label P f (readerBad B a (h+1) j p)) ≤ _
  apply bound.trans
  calc
    _ = (D N)^(-6*IntegerInputScales.B N)*(∑p∈S,(1:ℝ)/p) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _=>by ring)
    _  ≤  (D N)^(-6*IntegerInputScales.B N)*(D N)^(3:ℝ) :=
      mul_le_mul_of_nonneg_left logCharge (rpow_nonneg (zero_le_one.trans ambient.1) _)
    _ = _ := (rpow_add (zero_lt_one.trans_le ambient.1) _ _).symm

end MainMarkedReaderFloorLevelCm

#print axioms MainMarkedReaderFloorLevelCm.seed
