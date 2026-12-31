/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedAddressBudgetCm
public import MainMarkedEarlyFibreParentMeanCm
public import MainMarkedOwnMassCm
public import Wave3GMainRetimedMarkedMoment
public import Wave3GMainRetimedScalarTape
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainRetimedScalarTape
import all MainHybridLevelGapCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! The real retimed Main law pays the rational-address and ordinary
cofactor count exceptions before marking child erasures. -/
noncomputable section
namespace MainMarkedEarlyOwnMassCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildRationalGrid
open FifthOwnRationalPopulation (mesh rationalCutoff)
open Wave3GPrivateTenMainInputs (law sigma sigma_pos degree width fieldHeight)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base stop)
open MainRoutedSchedule (levelBits)
open FifthWindowCase (topBits)
open FifthIncomingPublic (BaseFamily)
open OriginalSignedRootTape (finiteMass finiteMean)
open PhysicalFiniteSampler (decode)
open private tape dimension from Wave3GMainRetimedScalarTape
open MainMarkedOwnMassCm (bad)
open private time_large from MainHybridLevelGapCm
open private high_big stock_geometry from MainRetimedPlanRateCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30500
set_option maxHeartbeats 7900000

theorem mass (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ) ≤ B) (bhi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime] (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → 1 ≤ j → j < 6 → 2<q → q ≤ 2^e → q ≤ 2^levelBits N 1 →
      LatePrivateCutoffs.units B N<q → 2^e' < q → (∀ p : ℕ,p.Prime → p ≤ y → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64 ≤ N.size) (env : 0<envSize M),
      let f := fun Q r=>family.form Q r
      PhysicalRootedLaw.count (law N B big env) (PhysicalRootedLaw.mark (q:=q) f)
        (fun z => if bad (N:=N) B y (2^e') M V z.1.1.1 z.1.1.2 (f z.1.1.1 z.1.1.2) z.2
          (decode (n+2) z.1.2) then 1 else 0)  ≤  54*(D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [MainMarkedAddressBudgetCm.rate rh grh blo,MainMarkedRationalGeometryCm.reached rh blo,
    MainMarkedEarlyFibreParentMeanCm.reached rh grh blo bhi,dimension,
    MainMarkedEarlyLevelCm.geometry bhi,stock_geometry,geometry,IntegerInputScales.schedule 2]
    with N address geo ordinary dim early stock ambient sched
  intro n q prime j e e' M V y deg j1 j6 q2 qcap qfirst qAbove active rough b irr mon bd family big env f
  obtain ⟨eq,eq',drop,etop,_,_,_,_,_,_,_⟩ := early j j6
  change e=levelBits N j at eq
  have elo : base N B ≤ e := by
    have baseStop : base N B ≤ stop N := by
      unfold stop base
      apply Nat.ceil_mono
      have n0 : 0 ≤ (FifthWindowCase.timeBits N:ℚ) := Nat.cast_nonneg _
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bhi.trans (by norm_num)) n0) (by norm_num)
    rw [eq]
    exact baseStop.trans (stock.2.1.trans (stock.2.2 j (by omega)).1)
  have qtop := qcap.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) etop)
  have g := geo e q elo etop prime.out qAbove qfirst
  let E := fun (Q r : ℕ) (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let F := fun (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) =>
    if bad (N:=N) B y (2^e') M V Q r (f Q r) s x then (1:ℝ) else 0
  let ε := (D N)^(-6*IntegerInputScales.B N)
  have ε0 : 0 ≤ ε := rpow_nonneg (zero_le_one.trans ambient.1) _
  have contact (Q r : ℕ) (s : ZMod q) (adm : admissible q Q r s) : 0<finiteMass N.size (sigma N B) (E Q r s) := by
    have p := (tape (B:=B) dim.2 (deg.trans_le dim.1) qtop q2 (f Q r) s adm (fun _=>0) (by simp)).1
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr prime.out.pos))).trans_le p
  have bound (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (s : ZMod q) (adm : admissible q Q r s) :
      finiteMean N.size (sigma N B) (E Q r s) (F Q r s)  ≤ 
        (if MainMarkedAddressBudgetCm.bad q y M V (mesh N) Q r s then 1 else 0)+ε := by
    let L := Wave3GMainTerminalTape.tape B N big (E Q r s)
    let count := MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) (f Q r) s
    let μ := finiteMean N.size (sigma N B) (E Q r s) count
    by_cases a : MainMarkedAddressBudgetCm.bad q y M V (mesh N) Q r s
    · rw [ite_eq_left a]
      have pay := OriginalUniformBandMix.rootMeanMono (sigma_pos B big) ((by decide : 0<64).trans_le big)
        (E Q r s) (contact Q r s adm).le (f:=F Q r s) (g:=fun _=>(1:ℝ)) (fun x=>by dsimp only [F]; split <;> norm_num)
      rw [OriginalUniformBandMix.rootMeanConst _ (contact Q r s adm)] at pay
      exact pay.trans (le_add_of_nonneg_right ε0)
    · rw [ite_eq_right a,zero_add]
      have priced := (ordinary (q:=q) (Q:=Q) (r:=r) j deg j1 j6 q2 qcap qAbove active rough hQ hr s adm
        irr mon bd family big a).2.2
      have same : L.prob (fun xs => μ/2 < |((FieldIncidences.candidates (MainParentChildIncidences.tapeForm Q r (f Q r) xs)
          (MainParentChildIncidences.carrier y M V Q r) (2^e') q s.val).card:ℝ)-μ|) =
          finiteMean N.size (sigma N B) (E Q r s) (F Q r s) := by
        rw [←Wave3GMainTerminalTape.actual_mean B N big (E Q r s) (contact Q r s adm)]
        apply L.congr
        intro xs seen
        have point := Wave3GMainTerminalTape.supported_of_mass B N big (E Q r s) (contact Q r s adm) xs seen
        rw [DyadicSearchLaw.completed,ite_eq_left point.1]
        have card := MainMarkedOrdinaryCountCm.count (y:=y) (cut:=2^e') (V:=V) (f Q r) s hQ hr (decode (n+2) xs) point.2
        change count (decode (n+2) xs) = ((FieldIncidences.candidates (MainParentChildIncidences.tapeForm Q r (f Q r) xs)
          (MainParentChildIncidences.carrier y M V Q r) (2^e') q s.val).card:ℝ) at card
        change (if μ/2 < |((FieldIncidences.candidates (MainParentChildIncidences.tapeForm Q r (f Q r) xs)
          (MainParentChildIncidences.carrier y M V Q r) (2^e') q s.val).card:ℝ)-μ| then 1 else 0) = F Q r s (decode (n+2) xs)
        rw [←card]
        simp only [F,bad,a,false_or]
        rfl
      rw [←same]
      exact priced
  change PhysicalRootedLaw.count (law N B big env) (PhysicalRootedLaw.mark f)
    (fun z => F z.1.1.1 z.1.1.2 z.2 (decode (n+2) z.1.2))  ≤  _
  rw [Wave3GMainRetimedMarkedMoment.marked_moment big env deg.symm f F,
    ←OriginalMainLocalCount.sameTape E F (fun Q _ r _ s adm => contact Q r s adm)]
  have cmp := markedMono q M
    (fun Q r s => (q:ℝ)*finiteMass N.size (sigma N B) (E Q r s)*finiteMean N.size (sigma N B) (E Q r s) (F Q r s))
    (fun Q r s => 3*((if MainMarkedAddressBudgetCm.bad q y M V (mesh N) Q r s then 1 else 0)+ε))
    (fun Q hQ r hr s adm => by
      have w := Wave3GMainRetimedMarkRoot.per_mark (B:=B) dim.2 (deg.trans_le dim.1) qtop q2 (f Q r) s adm
      have non := OriginalUniformBandMix.rootMeanMono (sigma_pos B big) ((by decide : 0<64).trans_le big)
        (E Q r s) (contact Q r s adm).le (f:=fun _=>0) (g:=F Q r s) (fun x=>by dsimp only [F]; split <;> norm_num)
      rw [OriginalUniformBandMix.rootMeanConst _ (contact Q r s adm)] at non
      exact mul_le_mul w (bound Q hQ r hr s adm) non (by norm_num))
  rw [markedScale,markedAdd] at cmp
  have early := address e q elo etop qAbove qfirst qcap
  have exponent : (D N)^(-7*IntegerInputScales.B N) ≤ ε := rpow_le_rpow_of_exponent_le ambient.1
    (by linarith only [sched.2.2.2.2.1])
  have charge := early.trans (mul_le_mul_of_nonneg_left exponent (by norm_num : (0:ℝ) ≤ 17))
  change _  ≤  54*ε
  exact cmp.trans ((mul_le_mul_of_nonneg_left (add_le_add charge (markedConst q M env ε0))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))

end MainMarkedEarlyOwnMassCm

#print axioms MainMarkedEarlyOwnMassCm.mass
