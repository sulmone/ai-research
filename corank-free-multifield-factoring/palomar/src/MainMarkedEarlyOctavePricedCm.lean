/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyOctaveAggregateCm
public import Batteries.Tactic.OpenPrivate
public import MainMarkedOctavePricesCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! Price the actual computed Main frame and its complete octave sum
with the reciprocal weight of the entering child. -/
noncomputable section
namespace MainMarkedEarlyOctavePricedCm

open Filter Finset Real IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation (rationalCutoff)
open FifthWindowCase (topBits)
open Wave3GPrivateTenMainInputs (fieldHeight degree law)
open MainRetimedCutRecurrenceCm (base stop)
open MainRoutedSchedule (levelBits)
open private stock_geometry from MainRetimedPlanRateCm
open MainRetimedMarkedReserveCm (level)
open MainMarkedOctaveDebitCm (load)
open MainMarkedOctaveFieldCm (scale levelCap)
open FifthIncomingPublic (BaseFamily)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7300000

theorem paid (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ)  ≤  B) (bhi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime] (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      n+2=degree N → 1 ≤ j → j < 6 → 4 ≤ q →
      LatePrivateCutoffs.units B N < q → q ≤ 2^e' →
      (∀ p : ℕ,p.Prime → p ≤ rationalCutoff N → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64 ≤ N.size) (env : 0<envSize M),
      ∀ bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop,
      let f := fun Q r=>family.form Q r
      let J := Ico e' e
      let mean := fun g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ =>
        PhysicalRootedLaw.count (law N B big env) (PhysicalRootedLaw.mark (q:=q) f)
          (fun z=>g z.1.1.1 z.1.1.2 z.2 z.1.2)
      mean (fun Q r s xs=>if bad Q r s xs then ∑k∈J,load B N e e' (2^k) f Q r s xs else 0) ≤ 
        ((D N)^(18135:ℝ)*mean (fun Q r s xs=>if bad Q r s xs then 1 else 0)+
          (D N)^(-3*IntegerInputScales.B N))/q := by
  filter_upwards [MainMarkedEarlyOctaveAggregateCm.charge rh grh blo bhi,MainMarkedEarlyLevelCm.geometry bhi,
    MainMarkedRationalGeometryCm.reached rh blo,stock_geometry,
    MainMarkedOctavePricesCm.rate] with N charge early geometry stock price
  intro n q prime j e e' M deg j1 j6 q4 above qcap rough b irr mon bd family big env bad f J mean
  obtain ⟨eq,eq',drop,top,_,_,_,_,_,_,_⟩ := early j j6
  change e=levelBits N j at eq
  have initial : e ≤ levelBits N 1 := by
    rw [eq]
    exact (stock.2.2 j (by omega)).2 j1
  have elo : base N B ≤ e := by
    have baseStop : base N B ≤ stop N := by
      unfold stop base
      apply Nat.ceil_mono
      have nonneg : 0 ≤ (FifthWindowCase.timeBits N:ℚ) := Nat.cast_nonneg _
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (bhi.trans (by norm_num)) nonneg) (by norm_num)
    rw [eq]
    exact baseStop.trans (stock.2.1.trans (stock.2.2 j (by omega)).1)
  have qBox := qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) drop)
  have qEarly := qBox.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) initial)
  have fit := (geometry e q elo top prime.out above qEarly).vFits
  have kN : J.card ≤ N.size := by
    rw [show J=Ico e' e from rfl,Nat.card_Ico]
    refine (Nat.sub_le _ _).trans (top.trans ?_)
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  let mass := mean (fun Q r s xs=>if bad Q r s xs then 1 else 0)
  have mass0 : 0  ≤  mass := by
    unfold mass mean PhysicalRootedLaw.count
    exact (law N B big env).mean_nonneg (fun z _=>sum_nonneg (fun s _=>by
      split
      · change 0  ≤  if bad z.1.1 z.1.2 s z.2 then (1:ℝ) else 0
        split <;> norm_num
      · exact le_rfl))
  let η := (D N)^(-7*IntegerInputScales.B N)
  let u := 2*((J.card:ℝ)+1)*sqrt (39*η)*scale N q
  let v := (J.card:ℝ)*(102*(D N)^(300010:ℝ)*sqrt η*scale N q)
  have paid :
      mean (fun Q r s xs=>if bad Q r s xs then ∑k∈J,load B N e e' (2^k) f Q r s xs else 0)  ≤ 
        (J.card:ℝ)*levelCap N q*mass+u+v := charge j deg j1 j6 elo q4 above qcap qBox qEarly fit rough irr mon bd family big env J (by exact Subset.rfl) bad
  have fees := price q J.card prime.out.pos kN
  rw [add_assoc] at paid
  refine paid.trans ((add_le_add (mul_le_mul_of_nonneg_right fees.1 mass0) fees.2).trans_eq ?_)
  change ((D N)^(18135:ℝ)/q)*mass+(D N)^(-3*IntegerInputScales.B N)/q=
    ((D N)^(18135:ℝ)*mass+(D N)^(-3*IntegerInputScales.B N))/q
  ring

end MainMarkedEarlyOctavePricedCm

#print axioms MainMarkedEarlyOctavePricedCm.paid
