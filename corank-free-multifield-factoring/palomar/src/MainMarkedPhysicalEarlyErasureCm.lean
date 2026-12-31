/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyOctavePricedCm
public import Batteries.Tactic.OpenPrivate
public import MainMarkedPhysicalErasureCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! Price the actual erased cofactor occurrences in the parent
bands by the marked mass of their entered child. -/
noncomputable section
namespace MainMarkedPhysicalEarlyErasureCm

open Filter Finset Real IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation (rationalCutoff)
open MainMarkedPhysicalErasureCm (raw)
open FifthWindowCase (topBits)
open Wave3GPrivateTenMainInputs (fieldHeight degree law)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base stop)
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
      LatePrivateCutoffs.units B N < q → q ≤ 2^e' → ¬q∣N →
      (∀ p : ℕ,p.Prime → p ≤ rationalCutoff N → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64 ≤ N.size) (env : 0<envSize M),
      ∀ bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop,
      let f := fun Q r=>family.form Q r
      let J := Ico e' e
      let P := law N B big env
      let Mbad := PhysicalRootedLaw.count P (PhysicalRootedLaw.mark (q:=q) f)
        (fun z=>if bad z.1.1.1 z.1.1.2 z.2 z.1.2 then 1 else 0)
      P.mean (fun z=>∑s : ZMod q,raw B N e e' J f bad z s)  ≤ 
        ((D N)^(18135:ℝ)*Mbad+(D N)^(-3*IntegerInputScales.B N))/q := by
  filter_upwards [MainMarkedEarlyOctavePricedCm.paid rh grh blo bhi,MainMarkedEarlyLevelCm.geometry bhi,
    MainMarkedRationalGeometryCm.reached rh blo,stock_geometry] with N paid early rationals stock
  intro n q prime j e e' M deg j1 j6 q4 above qcap qN rough b irr mon bd family big env bad f J P Mbad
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
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bhi.trans (by norm_num)) nonneg) (by norm_num)
    rw [eq]
    exact baseStop.trans (stock.2.1.trans (stock.2.2 j (by omega)).1)
  have qEarly := qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (drop.trans initial))
  have g := rationals e q elo top prime.out above qEarly
  have coprime (Q : ℕ) (hQ : Q∈fieldPrimes M) : Q.Coprime q :=
    (primeCoprime prime.out (fieldPrimeData hQ).1 (g.qFits.trans_lt (fieldPrimeData hQ).2.1)).symm
  have anchor (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) :
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ) := (family.valid Q hQ r hr).2.2.2.1
  have weighted := MainMarkedPhysicalErasureCm.charge (B:=B) e e' J big env deg.symm f bad coprime qN anchor
  exact weighted.trans (paid j deg j1 j6 q4 above qcap rough irr mon bd family big env bad)

end MainMarkedPhysicalEarlyErasureCm

#print axioms MainMarkedPhysicalEarlyErasureCm.paid
