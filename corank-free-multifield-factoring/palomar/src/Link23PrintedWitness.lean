/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LateAuxiliaryLocalLaws
import all LateAuxiliaryLocalLaws

@[expose] public section

namespace Link23PrintedWitness

open Filter Real IntegerInputScales FiniteExpectation OriginalFieldLaw
open FifthIncoming FifthIncomingPublic AuxiliaryOriginalMoment
open FifthOwnRationalPopulation (mesh)
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open OriginalMainCalibration (Mode)
open PhysicalAuxiliaryCountLaw (tape)
open LateAuxiliaryRealizedFloor (hitsOnWord)
open scoped Topology

private theorem zero_count_le_realized_tail {Ω : Type*} (p : Law Ω) (Z : Ω → ℝ) :
    p.prob (fun ω => Z ω = 0) ≤
      p.prob (fun ω => FiniteRealizedTail.failure (1/2) (p.mean Z) (Z ω)) := by
  apply p.prob_mono
  intro ω _ zero
  rw [zero, FiniteRealizedTail.failure, zero_sub, abs_neg]
  rcases lt_trichotomy (p.mean Z) 0 with negative | equal | positive
  · exact Or.inr (lt_of_lt_of_le (by linarith only [negative]) (abs_nonneg _))
  · exact Or.inl equal
  · exact Or.inr ((by linarith only [positive] : (1/2:ℝ)*p.mean Z < p.mean Z).trans_le (le_abs_self _))

/-- On the printed late auxiliary schedule, the probability of finding
no witness is bounded on both the exact finite coefficient tape and its
accepted law. The request is Brown's ordinary or one-parent test. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12 ≤ j)
    {r : Row} (row : r ∈ table j) (ω : ℝ) (ω0 : 0 < ω) (L : ℝ) (L0 : 0 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
      ∀ (n q p : ℕ) [NeZero q], n+2 = fieldDegree j N →
      0 < p → N.Coprime p → (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j r N q p →
      (∀ l : ℕ, l.Prime → l ≤ baseCut j N → ¬l∣N) →
      ∀ (b : Polynomial (ZMod 2)), Irreducible b → b.Monic → b.natDegree = n+2 →
      ∀ (base : BaseFamily N n (fieldHeight j N) b)
        (o : Mode (parentExp j r N) (exponent j r N) ω ω0),
      ∀ Q ∈ fieldPrimes (fieldHeight j N), ∀ a ∈ offsets (fieldHeight j N), ¬Q∣N →
      ∀ s : ZMod q, (q=1 ∨ admissible q Q a s) → ∀ jp : 0 < N.size,
      let M := fieldHeight j N
      let V := widthAt j r N
      let m := reference j r N q p
      let y := baseCut j N
      let nG := count q p y M V Q (a,s)
      m/2 ≤ nG → nG ≤ L*m → AuxiliaryClosePairs.count N q p y M V Q (a,s) ≤ L*m^2/sqrt (mesh N:ℝ) →
      let P := tape (Q:=Q) (r:=a) N jp (base.form Q a) s
      let Z := hitsOnWord p Q a s (base.form Q a) o.ask
      let A := PhysicalAcceptedMoments.accept (N:=N) Q a (base.form Q a)
      let K := conditioned P A
      P.prob (fun xs => Z xs = 0) ≤ (D N)^(-3*B N) ∧
      K.prob (fun xs => Z xs = 0) ≤ (D N)^(-3*B N) := by
  filter_upwards [LateAuxiliaryLocalLaws.both rh grh late row ω ω0 L L0] with N law
  intro nz odd rough n q p nq deg pp unit kind req roughCut b irr mon bd base o Q hQ a ha alive s phase jp
    M V m y nG minCount maxCount thin P Z A K
  have tail := law odd rough n q p deg pp unit kind req roughCut b irr mon bd
    base o Q hQ a ha alive s phase jp minCount maxCount thin
  exact ⟨(zero_count_le_realized_tail P Z).trans tail.1,
    (zero_count_le_realized_tail K Z).trans tail.2⟩

end Link23PrintedWitness

#print axioms Link23PrintedWitness.original
