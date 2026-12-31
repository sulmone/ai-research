/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideRootTransferCm
public import AuxiliaryCompletedLaw
import all AuxiliaryCompletedLaw

@[expose] public section

/-! The retimed root transfer controls the mass of exhausted tape
in the completed ordinary-count variance. -/
noncomputable section
namespace RetimedWideCompletedDebtCm

open Filter Real IntegerInputScales FifthIncoming AuxiliaryPrintedScales
open AuxiliaryFiniteTransfer (finite ideal)
open AuxiliaryCompletedLaw (missing)
open AuxiliarySquareExpansion (mass)
open ActualFieldDegree
open scoped Classical Topology

set_option maxHeartbeats 3500000
set_option maxRecDepth 17000

theorem bound {d K : ℝ} (degreeNonnegative : 0 ≤ d) (capNonnegative : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ n q Q r : ℕ, n+2 = degree d N →
    log (q:ℝ) ≤ K*H N → (q=1 ∨ q.Prime ∧ 2<q) →
    ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q), (q=1 ∨ admissible q Q r s) →
    0 < mass (Q:=Q) (r:=r) N f s ∧
      missing (Q:=Q) (r:=r) N f s ≤ 16*(q:ℝ)*exp (-(N.size:ℝ)^10) ∧
      (q ≠ 1 → missing (Q:=Q) (r:=r) N f s = 0) := by
  filter_upwards [RetimedWideRootTransferCm.finite degreeNonnegative capNonnegative] with N transfer
  intro n q Q r deg cap kind f s phase
  obtain ⟨lm, _, error⟩ := transfer n q Q r deg cap kind f s phase (fun _ => 1) (by simp)
  have qp : 0<q := kind.elim (fun e => e ▸ (by decide)) (fun h => h.1.pos)
  have mp : 0 < mass (Q:=Q) (r:=r) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le lm
  have exactRoot (neq : q ≠ 1) : missing (Q:=Q) (r:=r) N f s = 0 :=
    AuxiliaryCompletedLaw.missingRoot f s neq mp
  refine ⟨mp, ?_, exactRoot⟩
  by_cases main : q=1
  · have idealOne : ideal (Q:=Q) (r:=r) N f s (fun _=>1)=1 := by
      rw [ideal, ite_eq_left main]
      unfold FibreWeights.mean
      simp only [mul_one]
      have sp : (1:ℝ)≤noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
      have total : 0<∑'c : Fin (n+2)→ℤ,CoefficientLaw.raw (noise N:ℝ) c :=
        FibreWeights.positive (CoefficientLaw.summable sp) (fun c=>(exp_pos _).le)
          (j := fun _=>0) (exp_pos _)
      exact div_self total.ne'
    rw [idealOne] at error
    unfold missing
    linarith only [(abs_le.mp error).1]
  · rw [exactRoot main]
    positivity

end RetimedWideCompletedDebtCm

#print axioms RetimedWideCompletedDebtCm.bound
