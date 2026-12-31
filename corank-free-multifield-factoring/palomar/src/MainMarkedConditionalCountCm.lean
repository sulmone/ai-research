/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedCountTailCm

@[expose] public section

/-! Turn physical point and pair estimates into the centered ordinary
count tail on the exact completed marked Main tape. -/
noncomputable section
namespace MainMarkedConditionalCountCm

open Finset Filter Real IntegerInputScales
open FifthIncoming (childBox childReference fieldPrimes offsets)
open OriginalSignedRootTape (finiteMass finiteMean)
open FifthChildRootLaw (event)
open MainParentChildIncidences (carrier tapeForm)
open FieldIncidences (candidates Point)
open FifthChildPointCase (value)
open MainFibreResidualSquare (powerPrice residualPrice)
open OriginalMainProxyConcentration (order error)
open Wave3GPrivateTenMainInputs (sigma sigma_pos)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 6800000

theorem tail (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (B : ℚ) {n q y b M V Q r : ℕ} [Fact q.Prime],
      ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q) (big : 64≤N.size),
    let E := event (Q:=Q) (r:=r) f s
    let L := Wave3GMainTerminalTape.tape B N big E
    let S := childBox q y M V Q r s
    let count := MainMarkedCountTailCm.count (y:=y) (cut:=b) (M:=M) (V:=V) (Q:=Q) (r:=r) f s
    let μ := finiteMean N.size (sigma N B) E count
    let test := fun v x => ScalarPopulations.ordinary b (value q Q r f v x)
    let J := ShortDescent.angleBins N
    let m := childReference q y M V
    0<finiteMass N.size (sigma N B) E →
    ∀ (D P₁ P₂ P₃ density : ℝ) (score : Point→(Fin (n+2)→ℤ)→ℝ),
      let residual := fun x => ∑v∈S,score v x
      let proxy := fun x => count x-residual x
      0 < D → 0 ≤ P₂ → 0 < density → 1 < S.card → 0 < m →
      P₁+P₂≤powerPrice N → P₃+P₂^2≤powerPrice N →
      m/2 ≤ (S.card:ℝ) → exp ((2/1000:ℝ)*H N) ≤ m*density →
      ((FifthChildSlopeGrid.pairSet J S).card:ℝ) ≤ m^2/sqrt (J:ℝ) → (S.card:ℝ)*density≤C*D →
      (∀ v∈S,∀ x, |score v x|≤1 ∧ 0≤test v x ∧ 0≤test v x-score v x ∧ test v x-score v x≤P₂*density) →

      (∀ v∈S,∀ w∈S, v≠w →
        finiteMean N.size (sigma N B) E (fun x => test v x*test w x)≤P₃*density^2 ∧
        finiteMean N.size (sigma N B) E (test v)≤P₁*density) →
      (∀ v∈S,∀ w∈S, v≠w → 1/(J:ℝ) ≤ |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
        finiteMean N.size (sigma N B) E (fun x => score v x*score w x)≤residualPrice N*density^2) →
      finiteMean N.size (sigma N B) E (fun x => |proxy x/D-1|)≤2*error N →
      finiteMean N.size (sigma N B) E (fun x => |proxy x/D-1|^order N)≤2*(error N)^order N →
      Q∈fieldPrimes M → r∈offsets M →
      L.prob (fun xs => μ/2 < |((candidates (tapeForm Q r f xs) (carrier y M V Q r) b q s.val).card:ℝ)-μ|)≤
        (IntegerInputScales.D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [MainFibreConditionalTail.prices C,MainFibreResidualSquare.payments,geometry] with N prices payments geo
  intro B n q y b M V Q r prime f s big E L S count μ test J m mass D P₁ P₂ P₃ density score residual proxy
    Dp P₂0 bp many mp m1 m2 pop low close budget point pair far proxOne proxHigh hQ hr
  have jPos : 0<N.size := (by decide : 0<64).trans_le big
  have p0 : 0≤powerPrice N := rpow_nonneg (zero_le_one.trans geo.1) _
  have η0 : 0≤residualPrice N := rpow_nonneg (zero_le_one.trans geo.1) _
  have scaled := MainFibreResidualSquare.squareByPositive E S test score (powerPrice N) P₁ P₂ P₃ density
    (residualPrice N) jPos (sigma_pos B big) mass many bp.le P₂0 η0 m1 m2 point pair far
  have normalized := MainFibreResidualSquare.normalize E residual (powerPrice N) (H N) (residualPrice N) m density
    (S.card:ℝ) ((FifthChildSlopeGrid.pairSet J S).card:ℝ) J C D p0 η0 mp bp
    (Nat.cast_pos.mpr (zero_lt_one.trans many)) Dp pop low close budget payments.1 payments.2 scaled
  have decomposition (x : Fin (n+2)→ℤ) : count x=proxy x+residual x := by dsimp only [proxy]; ring
  have cut := MainMarkedCountTailCm.reached (N:=N) (B:=B) (y:=y) (cut:=b) (V:=V) f s hQ hr big mass
    D proxy residual (order N) (7*C^2*residualPrice N) (2*(error N)^order N) Dp decomposition
    (proxOne.trans prices.2.1) proxHigh normalized prices.2.2.1
  exact cut.trans prices.2.2.2

end MainMarkedConditionalCountCm

#print axioms MainMarkedConditionalCountCm.tail
