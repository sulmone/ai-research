/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedChildLoss
public import MainRoutedEarlyExcess
import all MainRoutedEarlyExcess

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedLoadDebit

open Filter Real Finset FifthWindowCase FifthIncoming FifthIncomingPublic
open Wave3GPrivateTenMainInputs (law fieldHeight degree sigma sigma_pos)
open FiniteExpectation OriginalFiniteCoefficientLaw OriginalFieldLaw
open scoped Classical Topology BigOperators

set_option maxHeartbeats 3600000
set_option maxRecDepth 15500

def sampler (N : ℕ) (B : ℚ) (large : 64 ≤ N.size) : Sampler := by
  let j := N.size
  let σ := sigma N B
  have sp := sigma_pos B large
  have bound := DyadicCoefficientDraw.proposal_bounds sp ((by decide : 0<64).trans_le large)
  exact ⟨j,σ,(fun a => (DyadicCoefficientDraw.weight σ j a:ℝ)),DyadicCoefficientDraw.proposalSize σ j,large,
    by exact_mod_cast bound.1,by exact_mod_cast bound.2,(fun a ha => (DyadicCoefficientDraw.weights sp ha).1),
    (fun a ha => (DyadicCoefficientDraw.weights sp ha).2)⟩

theorem mark_eq {N n q : ℕ} [NeZero q] {B : ℚ} (large : 64 ≤ N.size)
    (env : 0<envSize (fieldHeight N)) (deg : degree N=n)
    (f : ℕ→ℕ→FieldIncidences.Form n)
    (g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    PhysicalRootedLaw.count (law N B large env) (PhysicalRootedLaw.mark f)
      (fun z => g z.1.1.1 z.1.1.2 z.2 z.1.2) =
    markedMean (sampler N B large) (fieldHeight N) f g := by
  unfold PhysicalRootedLaw.count PhysicalRootedLaw.mark
  let k := fun Q r xs=>∑t : ZMod q,if marked Q r (f Q r) t xs then g Q r t xs else 0
  rw [Wave3GPrivateTenMainInputs.integrate N B large env k]
  unfold markedMean
  apply congrArg (originalMean (fieldHeight N))
  funext Q r
  rw [deg,OriginalFiniteCoefficientLaw.original]
  rfl

/-- The exact reached load bound is consumed before the bad-descendant
mark is exposed. The error is the squared excess of the same load in
the same retimed-root distribution. -/
theorem debit_of_excess {N n q : ℕ} [NeZero q] {B : ℚ}
    (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N)) (deg : degree N=n)
    (f : ℕ→ℕ→FieldIncidences.Form n)
    (I : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) (cap error : ℝ) (ep : 0 < error) :
    let P := law N B large env
    let mark := PhysicalRootedLaw.mark (q:=q) f
    let count (g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :=
        PhysicalRootedLaw.count P mark (fun z => g z.1.1.1 z.1.1.2 z.2 z.1.2)
    count (fun _ _ _ _ => 1) ≤ 3 →
    count (fun Q r t xs => (max (I Q r t xs-cap) 0)^2) ≤ error^2 →
    count (fun Q r t xs => if bad Q r t xs then I Q r t xs else 0)≤
      cap*count (fun Q r t xs => if bad Q r t xs then 1 else 0)+2*error := by
  intro P mark count mass tail
  have eq (g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
      count g=markedMean (sampler N B large) (fieldHeight N) f g := mark_eq large env deg f g
  simp only [eq] at mass tail ⊢
  exact MainRoutedEarlyExcess.debitOfExcess (sampler N B large) f I bad cap error ep mass tail

end Wave3GMainRetimedLoadDebit

#print axioms Wave3GMainRetimedLoadDebit.debit_of_excess
