/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridMarkedCleanCm
public import MainMarkedUniformReportConfidenceCm

@[expose] public section

/-! Test numerical recognition on the actual clean cofactor carrier.
Each prime divisor in the active interval has its literal child slope. -/
noncomputable section
namespace MainMarkedUniformCleanRecognizableCm

open Finset Filter
open BitYSource.Rank (Request)
open FifthIncoming
open FifthSourceIncidence (pointSlope)
open FieldIncidences (Point atChild)
open MainHybridMarkedCleanCm (clean keys subset)
open MainHybridMarkedGateCm (ordinaryPoints rationalPoints ordinary_subset)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

variable {N : ℕ}

theorem avoids (r : Request N) (s : ZMod r.s.q) (bad : ∀ q : ℕ,ZMod q→Prop)
    (prime : r.s.q.Prime) (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M)
    (root : FieldIncidences.isRoot r.F r.s.q s.val) (gap : r.params.Y≤r.s.V/2)
    {v : Point} (hv : v∈clean r s bad) {q : ℕ} (qp : q.Prime)
    (above : r.params.base < q) (cap : q≤r.params.Y) (dvd : q∣(r.task true v).b) :
    ¬bad q (pointSlope q v) := by
  have inKeys : q∈keys r := mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,cap⟩,qp⟩
  have vr := ordinary_subset r s prime hq hr root (subset r s bad hv)
  have vb := (mem_product.mp (mem_filter.mp vr).1).2
  have den := (denominatorData vb).2.1
  have unit : v.2.Coprime q := (primeCoprime qp (denominatorData vb).1 (cap.trans_lt (gap.trans_lt den))).symm
  have divided : q∣FieldIncidences.norm r.F v/r.s.q := by
    simpa [Request.task,BitPrivateInternalInput.norm_eq] using dvd
  let _ : Fact q.Prime := ⟨qp⟩
  have residue : (pointSlope q v).val<q := ZMod.val_lt _
  have incidence : atChild r.F r.s.q q (pointSlope q v).val v := ⟨unit,rfl,divided⟩
  have allowed := (mem_filter.mp hv).2 q inKeys _ (mem_range.mpr residue) incidence
  simpa only [ZMod.natCast_zmod_val] using allowed

theorem gates (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {ε : ℝ} (ep : 0 < ε) (models : TargetTriples ε) :
    ∃ cutoff : ℕ,∀ (N : ℕ) (r : Request N) (s : ZMod r.s.q) (bad : ∀ q : ℕ,ZMod q→Prop),
      0<N → cutoff≤r.params.base → r.params.base≤r.params.Y → cutoff≤r.params.y → r.params.live=true →
      r.s.q.Prime → r.s.Q∈fieldPrimes r.s.M → r.s.r∈offsets r.s.M → FieldIncidences.isRoot r.F r.s.q s.val →
      r.params.Y≤r.s.V/2 →
      (∀ v∈clean r s bad,(r.task true v).b≤N^3) →
      (∀ q (u : ZMod q),NumericalPrimeBands.bad q → bad q u) →
      (∀ x,0 < x → x≤N^3 →
        16*(FifthPrintedGateWiring.incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y x)).card≤
          Fintype.card (MainHybridTrialLawCm.RatTape r)) ∧
      MainHybridMarkedGateCm.AlgebraicBudget r (clean r s bad) := by
  obtain ⟨cutoff,num⟩ := MainMarkedUniformReportConfidenceCm.numerical rh grh lpp ep models
  refine ⟨cutoff,?_⟩
  intro N r s bad N0 base sub rational live prime hQ hr root gap fit covers
  let _ : Fact r.s.q.Prime := ⟨prime⟩
  obtain ⟨_,_,both⟩ := MainInternalNumerical.shape (y:=r.params.y) (V:=r.s.V) (z:=r.params.Y) s r.F hQ hr root
  have smooth (v : Point) (hv : v∈clean r s bad) : SmoothIntervals.smooth r.params.Y (r.task true v).b := by
    have hs := (both v (subset r s bad hv)).2.2
    simpa [Request.task,BitPrivateInternalInput.norm_eq] using hs
  exact num N r N0 base sub rational live _ smooth fit (fun _ v hv q qp above dvd cap exceptional=>
    avoids r s bad prime hQ hr root gap hv qp above cap dvd (covers q _ exceptional))

end MainMarkedUniformCleanRecognizableCm

#print axioms MainMarkedUniformCleanRecognizableCm.gates
