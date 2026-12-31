/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorResident
public import Wave3GMainFloorAddressBudget
public import Wave3GMainRetimedMarkedMoment
import all Wave3GMainRetimedScalarTape

@[expose] public section

noncomputable section
namespace Wave3GMainFloorResidentMass

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation AuxiliaryPrintedScales
open Wave3GPrivateTenMainInputs (law sigma sigma_pos degree base)
open FifthChildAlgebra
open Wave3GMainFloorVariance (relativeFactor varianceFactor)
open Wave3GMainFloorSquare (testValue)
open Wave3GMainWidenedRoom (searchWidth)
open OriginalSignedRootTape FiniteExpectation
open FifthChildRationalGrid (markedMean markedMono markedAdd markedScale markedConst)
open scoped Classical Topology BigOperators

open private tape dimension from Wave3GMainRetimedScalarTape

set_option maxRecDepth 18000
set_option maxHeartbeats 10800000

/-- The expected number of insufficient last-active Main roots on
the original fresh field law. Every count is read on its actual
resident word and at the exact retimed floor. -/
theorem mass (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : TenScreenSchedule.A_10 ≤ (B:ℝ)) (bhi : (B:ℝ) ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime],
    n+2=degree N → 2 < q → LatePrivateCutoffs.units B N < q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let δ := TenScreenSchedule.delta_10
    let M := height δ N
    let V := alphabet δ (searchWidth (B:ℝ)) N
    let y := alphabet δ 1000 N
    (∀l : ℕ,l.Prime → l ≤ y → ¬l∣N) →
    ∀ {g : Polynomial (ZMod 2)},Irreducible g → g.Monic → g.natDegree=n+2 →
    ∀ (family : BaseFamily N n M g) (large : 64 ≤ N.size) (env : 0 < envSize M),
    let f := fun Q r=>family.form Q r
    let A := law N B large env
    let dFloor := exp (-(((1/δ+δ*searchWidth (B:ℝ)+Wave3GMainTerminalRoom.mainNoiseRate)/(3*(B:ℝ))+1/1000)*H N))
    let θ := (childReference q y M V/4)*dFloor
    let Z := fun Q r s (x : Fin (n+2)→ℤ)=>∑v∈childBox q y M V Q r s,testValue B N n q Q r (f Q r) v x
    PhysicalRootedLaw.count A (PhysicalRootedLaw.mark (q:=q) f)
      (fun z=>if Z z.1.1.1 z.1.1.2 z.2 (PhysicalFiniteSampler.decode (n+2) z.1.2)<θ then 1 else 0) ≤ 3*(17+72*varianceFactor)*(D N)^(-7*IntegerInputScales.B N) := by
  have dp : 0 < TenScreenSchedule.delta_10 := by norm_num [TenScreenSchedule.delta_10]
  have bp : 0<(B:ℝ) := (by norm_num [TenScreenSchedule.A_10] : 0 < TenScreenSchedule.A_10).trans_le blo
  have wp : 0 < searchWidth (B:ℝ) := by unfold searchWidth; positivity
  have wlo : (B:ℝ)+9/1000 ≤ searchWidth (B:ℝ) := by unfold searchWidth; linarith
  have whi : searchWidth (B:ℝ) ≤ (B:ℝ)+13/1000 := by unfold searchWidth; linarith
  filter_upwards [Wave3GMainFloorParams.bounds blo bhi,Wave3GMainFloorAddressBudget.rate rh grh blo bhi,
    Wave3GMainFloorResident.resident rh grh blo bhi,dimension,geometry,
    Wave3GMainFloorAxes.axes rh blo bhi wlo whi (by norm_num : (0:ℝ) ≤ 97/100)
      (alphabet TenScreenSchedule.delta_10 (searchWidth (B:ℝ))) (alphabetScale _ _ dp wp)]
    with N params addr resident dim geo axes
  intro n q qp deg q2 qmin qcap δ M V y rough g irr mon bd family large env f A dFloor θ Z
  obtain ⟨qlo,qt,_,Vcap,Vprime⟩ := params q qmin qcap
  let E := fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let F := fun Q r s x=>if Z Q r s x<θ then (1:ℝ) else 0
  let W := fun Q r s=>(q:ℝ)*finiteMass N.size (sigma N B) (E Q r s)
  let η := (D N)^(-7*IntegerInputScales.B N)
  let ε := 72*varianceFactor*η
  let bad := Wave3GMainFloorAddressBudget.bad q y M V (mesh N)
  have η0 : 0 ≤ η := rpow_nonneg (zero_le_one.trans geo.1) _
  have ε0 : 0 ≤ ε := by unfold ε varianceFactor Wave3GMainFloorCloseCells.constant; positivity
  have contact (Q r : ℕ) (s : ZMod q) (adm : admissible q Q r s) :
      0 < finiteMass N.size (sigma N B) (E Q r s) := by
    have low := (tape (B:=B) dim.2 (deg.trans_le dim.1) qt q2 (f Q r) s adm (fun _=>0) (by simp)).1
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr (Fact.out : q.Prime).pos))).trans_le low
  have bound (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (s : ZMod q) (adm : admissible q Q r s) :
      finiteMean N.size (sigma N B) (E Q r s) (F Q r s) ≤ (if bad Q r s then 1 else 0)+ε := by
    let L := Wave3GMainTerminalTape.tape B N large (E Q r s)
    have eq : L.prob (fun xs=>Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)<θ)=
        finiteMean N.size (sigma N B) (E Q r s) (F Q r s) := by
      rw [←Wave3GMainTerminalTape.actual_mean B N large (E Q r s) (contact Q r s adm) (F Q r s)]
      apply L.congr
      intro xs hx
      unfold DyadicSearchLaw.completed
      rw [ite_eq_left (Wave3GMainTerminalTape.supported_of_mass B N large (E Q r s) (contact Q r s adm) xs hx).1]
    rw [←eq]
    by_cases b : bad Q r s
    · rw [ite_eq_left b]
      apply le_trans _ (le_add_of_nonneg_right ε0)
      have o := L.prob_mono (A:=fun xs=>Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)<θ)
        (B:=fun _=>True) (fun _ _ _=>True.intro)
      simpa only [Law.prob,ite_true,Law.mean_const] using o
    · rw [ite_eq_right b,zero_add]
      have count : childReference q y M V/2 ≤ ((childBox q y M V Q r s).card:ℝ) :=
        le_of_not_gt (fun h=>b (Or.inl h))
      have thin : ((FifthChildSlopeGrid.pairSet (mesh N) (childBox q y M V Q r s)).card:ℝ) ≤ Wave3GMainFloorCloseCells.constant*(childReference q y M V)^2/sqrt (mesh N:ℝ) :=
        le_of_not_gt (fun h=>b (Or.inr h))
      obtain ⟨lower,rare⟩ := resident deg q2 qt qlo qcap Vcap Vprime hQ hr rough s adm count thin irr mon bd family large
      have part (xs : List (Option ℤ)) (low : Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)<θ) :
          Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)<
            (∑v∈childBox q y M V Q r s,FixedContentBand.dens (base N B)
              ⌊Wave3GMainRetimedSite.radius B N n q (FifthSourceUnit.step Q r v).natAbs v⌋₊ 1)/2 := by
        apply low.trans_le
        let S := childBox q y M V Q r s
        let h := fun v => (FifthSourceUnit.step Q r v).natAbs
        let d := fun v=>FixedContentBand.dens (base N B) ⌊Wave3GMainRetimedSite.radius B N n q (h v) v⌋₊ 1
        have site (v : ℕ×ℕ) (hv : v∈S) : dFloor ≤ d v := by
          let data := pointData s hQ hr hv
          let p := Wave3GMainRetimedSite.siteOf data
          have vp : 0 < V := Nat.pow_pos (by decide)
          have vProof := axes n q (h v) v deg (Fact.out : q.Prime).pos p.pos vp qcap
            p.low p.high p.left p.right data.below.le
          exact vProof.2.2.2.2.2.2.2.2.2.2.2
        have pay : (S.card:ℝ)*dFloor ≤ ∑ v∈S,d v := by
          simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) site
        have d0 : 0 ≤ dFloor := (exp_pos _).le
        have a := (mul_le_mul_of_nonneg_right count d0).trans pay
        change (childReference q y M V/4)*dFloor ≤ (∑v∈S,d v)/2
        linarith only [a]
      have mono := L.prob_mono (A:=fun xs=>Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)<θ)
        (B:=fun xs=>Z Q r s (PhysicalFiniteSampler.decode (n+2) xs)<
          (∑v∈childBox q y M V Q r s,FixedContentBand.dens (base N B)
            ⌊Wave3GMainRetimedSite.radius B N n q (FifthSourceUnit.step Q r v).natAbs v⌋₊ 1)/2)
        (fun xs _=>part xs)
      exact mono.trans rare
  change PhysicalRootedLaw.count A (PhysicalRootedLaw.mark (q:=q) f)
    (fun z=>F z.1.1.1 z.1.1.2 z.2 (PhysicalFiniteSampler.decode (n+2) z.1.2)) ≤ _
  unfold A
  rw [Wave3GMainRetimedMarkedMoment.marked_moment large env deg.symm f F,
    ←OriginalMainLocalCount.sameTape E F (fun Q _ r _ s adm=>contact Q r s adm)]
  have g := markedMono q M _ (fun Q r s=>3*((if bad Q r s then 1 else 0)+ε))
    (fun Q hQ r hr s adm=>by
      have w := Wave3GMainRetimedMarkRoot.per_mark (B:=B) dim.2 (deg.trans_le dim.1) qt q2 (f Q r) s adm
      have w0 : 0 ≤ W Q r s := mul_nonneg (Nat.cast_nonneg _) (contact Q r s adm).le
      have e0 : 0 ≤ (if bad Q r s then (1:ℝ) else 0)+ε := add_nonneg (by split <;> norm_num) ε0
      exact mul_le_mul (show W Q r s ≤ 3 from w) (bound Q hQ r hr s adm)
        (by
          have q := OriginalUniformBandMix.rootMeanMono (sigma_pos B large)
            ((by decide : 0<64).trans_le large) (E Q r s) (contact Q r s adm).le
            (f:=fun _=>0) (g:=F Q r s) (fun x=>by dsimp only [F];split <;> norm_num)
          rwa [OriginalUniformBandMix.rootMeanConst _ (contact Q r s adm)] at q) (by norm_num))
  rw [markedScale,markedAdd] at g
  have rare := addr q qmin qcap
  have const := markedConst q M env ε0
  exact g.trans ((mul_le_mul_of_nonneg_left (add_le_add rare const) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by unfold ε η; ring))

end Wave3GMainFloorResidentMass

#print axioms Wave3GMainFloorResidentMass.mass
