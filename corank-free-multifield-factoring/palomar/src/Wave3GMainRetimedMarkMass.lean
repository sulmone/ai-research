/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedMarkRoot
public import Wave3GTerminalLaw
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedMarkMass

open Filter Finset Real FifthWindowCase FifthIncoming FifthIncomingPublic
open Wave3GPrivateTenMainInputs (law fieldHeight degree sigma sigma_pos)
open FiniteExpectation OriginalFiniteCoefficientLaw OriginalFieldLaw OriginalSignedRootTape
open scoped Classical Topology BigOperators

open private degreeFits from Wave3GTerminalLaw

set_option maxHeartbeats 650000
set_option maxRecDepth 13000

private theorem exact_mass {n Q r q σ j : ℕ} (sp : 0 < σ) (jp : 0 < j)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (adm : admissible q Q r s) :
    let C := vectors σ j sp jp (n+2)
    C.mean (fun xs => if marked Q r f s xs then (1:ℝ) else 0)=
      finiteMass j σ (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) := by
  intro C
  let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  have h := OriginalFiniteCoefficientLaw.original σ j sp jp (n+2)
    (DyadicSearchLaw.completed (R.indicator (fun _=>1)))
  change C.mean (DyadicSearchLaw.completed (R.indicator (fun _=>1))) = finiteMass j σ R at h
  rw [←h]
  apply C.congr
  intro xs hx
  have len := (LateMainSourceWordSupport.word sp jp (n+2) hx).1
  exact (if_congr (FifthIncomingDebit.markSupport f s adm len) rfl rfl).trans
    (congrFun (OriginalMainCountAtPrintedStep.nativeMask R (fun _=>1)) xs)

private theorem address_mass {N n q Q r : ℕ} [Fact q.Prime] {B : ℚ}
    (large : 2000 ≤ N.size) (fit : n+2 ≤ N.size) (qtop : q ≤ 2^topBits N) (q2 : 2 < q)
    (f : FieldIncidences.Form (n+2)) :
    let C := vectors (sigma N B) N.size (sigma_pos B ((by decide : 64 ≤ 2000).trans large))
      ((by decide : 0 < 2000).trans_le large) (n+2)
    C.mean (fun xs=>∑ s : ZMod q,if marked Q r f s xs then (1:ℝ) else 0) ≤ 3 := by
  intro C
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have one (s : ZMod q) :
      C.mean (fun xs=>if marked Q r f s xs then (1:ℝ) else 0) ≤ 3/(q:ℝ) := by
    by_cases adm : admissible q Q r s
    · rw [exact_mass _ _ f s adm]
      apply (le_div_iff₀ qp).mpr
      rw [mul_comm]
      exact Wave3GMainRetimedMarkRoot.per_mark large fit qtop q2 f s adm
    · have no (xs : List (Option ℤ)) : ¬marked Q r f s xs := fun h=>adm h.1
      simp only [no,ite_false,Law.mean_const]
      positivity
  rw [C.mean_sum]
  apply (sum_le_sum (fun s _=>one s)).trans_eq
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp [qp.ne']

/-- Sum the per-root bounds on the exact retimed Main coefficient and
fresh-address law. This pays the total marked mass prior to applying a
child mask or examining its weighted load. -/
theorem mark_mass :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) (large : 64 ≤ N.size) (env : 0 < envSize (fieldHeight N))
      (n q : ℕ) [Fact q.Prime],n+2=degree N → 2 < q → q ≤ 2^topBits N →
      ∀ f : ℕ→ℕ→FieldIncidences.Form (n+2),
      PhysicalRootedLaw.count (law N B large env) (PhysicalRootedLaw.mark (q:=q) f) (fun _=>1) ≤ 3 := by
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [degreeFits dp du,InputDegreeScale.sizeTop.eventually_ge_atTop 2000] with N fit big
  intro B large env n q prime deg q2 qtop f
  have dim := deg.trans_le fit
  let g (Q r : ℕ) (xs : List (Option ℤ)) :=
    ∑ s : ZMod q,if marked Q r (f Q r) s xs then (1:ℝ) else 0
  change (law N B large env).mean (fun z=>g z.1.1 z.1.2 z.2) ≤ 3
  rw [Wave3GPrivateTenMainInputs.integrate N B large env g]
  have bounded (Q r : ℕ) :
      (vectors (sigma N B) N.size (sigma_pos B large)
        ((by decide : 0 < 64).trans_le large) (degree N)).mean (g Q r) ≤ 3 := by
    rw [←deg]
    exact address_mass (B:=B) big dim qtop q2 (f Q r)
  refine (originalMono _ _ _ (fun Q _ r _=>bounded Q r)).trans_eq ?_
  rw [←PhysicalUnmarkedLaw.rationalMean _ env (fun _ _ => 3),Law.mean_const]

end Wave3GMainRetimedMarkMass

#print axioms Wave3GMainRetimedMarkMass.mark_mass
