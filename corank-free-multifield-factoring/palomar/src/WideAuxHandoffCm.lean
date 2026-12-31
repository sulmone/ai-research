module

public import WideAuxNumericScheduleCm
public import WideNarrowAlphabetCm
public import Batteries.Tactic.OpenPrivate
import all BitAuxiliaryNumberSchedule

@[expose] public section

/-! The actual wide rational labels fall within the exact narrow-ladder
ceiling when the reached auxiliary field has the paid degree. -/
noncomputable section
namespace WideAuxHandoffCm

open Filter BitTape.Public
open WideAuxNumericScheduleCm (Rates mount rationalCutoff auxiliary)
open private alphabet_value from BitAuxiliaryNumberSchedule

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

theorem alphabet (r : Rates) {N d : ℕ}
    (degree : d = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) N) (x : ℚ) :
    auxiliary r N d x = AuxiliaryPrintedScales.alphabet (RetimedWideGeometryCm.degreeRate r.base) x N := by
  unfold auxiliary AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits AuxiliaryPrintedScales.time
  rw [alphabet_value,r.degree_real,degree]

theorem cutoff (r : Rates) {N d : ℕ}
    (degree : d = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) N)
    (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) :
    rationalCutoff r N d = AuxiliaryPrintedScales.alphabet (RetimedWideGeometryCm.degreeRate r.base)
      RetimedWideGeometryCm.rationalCap N := by
  rw [rationalCutoff,alphabet r degree,rad]

theorem narrow (r : Rates) (positive : 0 < (r.base : ℝ))
    (rad : (r.rational : ℝ) = RetimedWideGeometryCm.rationalCap) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Field N,
      f.d = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) N →
      ∀ p occ i coins tail w, (mount r f).top p coins = some (.row w,tail) →
      ∀ q e, (.inl (.prime q),e) ∈ (WideAuxSignedCm.rule occ i p w).2 →
        q ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103/100) N := by
  filter_upwards [WideNarrowAlphabetCm.coverage positive] with N cover
  intro f degree p occ i coins tail w hit q e present
  have low := WideRelaxedAuxSourceCm.low (mount r f) p occ i hit present
  change q ≤ rationalCutoff r N f.d at low
  rw [cutoff r degree rad] at low
  exact low.trans cover

end WideAuxHandoffCm

#print axioms WideAuxHandoffCm.narrow
