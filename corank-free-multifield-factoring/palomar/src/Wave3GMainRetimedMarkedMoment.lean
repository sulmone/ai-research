/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedMarkMass

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedMarkedMoment

open Filter Real Finset FifthIncoming FifthIncomingPublic
open Wave3GPrivateTenMainInputs (law degree fieldHeight sigma sigma_pos)
open FiniteExpectation OriginalFiniteCoefficientLaw OriginalSignedRootTape
open scoped Classical Topology BigOperators

set_option maxHeartbeats 1100000
set_option maxRecDepth 14500

private theorem one_root {n Q r q σ j : ℕ} (sp : 0<σ) (jp : 0<j)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (adm : admissible q Q r s)
    (F : (Fin (n+2)→ℤ)→ℝ) :
    let C := vectors σ j sp jp (n+2)
    C.mean (fun xs => if marked Q r f s xs then F (PhysicalFiniteSampler.decode (n+2) xs) else 0)=
      DyadicCoefficientDraw.tape σ j (n+2) (DyadicSearchLaw.completed
        ((FifthChildRootLaw.event (Q:=Q) (r:=r) f s).indicator F)) := by
  intro C
  let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  have h := OriginalFiniteCoefficientLaw.original σ j sp jp (n+2) (DyadicSearchLaw.completed (R.indicator F))
  change C.mean (DyadicSearchLaw.completed (R.indicator F)) =
       DyadicCoefficientDraw.tape σ j (n+2) (DyadicSearchLaw.completed (R.indicator F)) at h
  rw [←h]
  apply C.congr
  intro xs hx
  have len := (LateMainSourceWordSupport.word sp jp (n+2) hx).1
  exact (if_congr (FifthIncomingDebit.markSupport f s adm len) rfl rfl).trans
    (congrFun (OriginalMainCountAtPrintedStep.nativeMask R F) xs)

/-- The actual fresh Main law averages its true marked finite
coefficient expectation over the original address and public root
labels. The residual is evaluated on the reached field, not a
resampled field. -/
theorem marked_moment {N n q : ℕ} [NeZero q] {B : ℚ}
    (large : 64 ≤ N.size) (env : 0 < envSize (fieldHeight N)) (dn : degree N=n+2)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (F : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ) :
    PhysicalRootedLaw.count (law N B large env) (PhysicalRootedLaw.mark f)
        (fun z=>F z.1.1.1 z.1.1.2 z.2 (PhysicalFiniteSampler.decode (n+2) z.1.2)) =
      originalMean (fieldHeight N) (fun Q r=>∑ s : ZMod q,if admissible q Q r s then
        DyadicCoefficientDraw.tape (sigma N B) N.size (n+2) (DyadicSearchLaw.completed
          ((FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s).indicator (F Q r s))) else 0) := by
  let g := fun Q r xs=>∑ s : ZMod q,if marked Q r (f Q r) s xs then
    F Q r s (PhysicalFiniteSampler.decode (n+2) xs) else 0
  change (law N B large env).mean (fun z=>g z.1.1 z.1.2 z.2)=_
  rw [Wave3GPrivateTenMainInputs.integrate N B large env g,dn]
  apply congrArg (originalMean (fieldHeight N))
  funext Q r
  unfold g
  rw [Law.mean_sum]
  apply sum_congr rfl
  intro s _
  by_cases a : admissible q Q r s
  · rw [ite_eq_left a]
    exact one_root (sigma_pos B large) ((by decide : 0 < 64).trans_le large) (f Q r) s a (F Q r s)
  · have no (xs : List (Option ℤ)) : ¬marked Q r (f Q r) s xs := fun h=>a h.1
    simp only [no,ite_false,Law.mean_const,a]

end Wave3GMainRetimedMarkedMoment

#print axioms Wave3GMainRetimedMarkedMoment.marked_moment
