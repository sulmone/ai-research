/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRecognitionDebitCm

@[expose] public section

/-! Add the exact exceptional-prime mask to a reached Main child
failure mask while retaining the original marked field measure. -/
noncomputable section
namespace MainMarkedRecognitionUnionCm

open Filter Finset Real IntegerInputScales OriginalFieldLaw
open FifthIncoming FifthIncomingPublic
open FifthWindowCase (topBits)
open Wave3GPrivateTenMainInputs (law degree fieldHeight)
open MainRetimedMarkedReserveCm (level)
open MainMarkedLateTotalErasureCm (children)
open MainMarkedReaderStepCm (label label_sum total readerBad)
open BitTape.Private.Entry (Setting)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 6500000

theorem label_or {n p : ℕ} (P : FiniteExpectation.Law PhysicalRootedLaw.Tape)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (A B : ℕ→ℕ→ZMod p→List (Option ℤ)→Prop) (prime : p.Prime) :
    label P f (fun Q r s xs=>A Q r s xs ∨ B Q r s xs)≤label P f A+label P f B := by
  rw [label_sum P f _ prime,label_sum P f A prime,label_sum P f B prime,←P.mean_add]
  apply P.mono
  intro z _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases m : marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 <;>
    by_cases a : A z.1.1 z.1.2 (t:ZMod p) z.2 <;> by_cases b : B z.1.1 z.1.2 (t:ZMod p) z.2 <;>
    simp [m,a,b]

theorem bound (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop,∀ {n k : ℕ} (h j : ℕ),level N B (j+1)≤topBits N → n+2=degree N →
    ∀ (big : 64≤N.size) (env : 0<envSize (fieldHeight N))
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : PhysicalRootedLaw.Tape→Setting k N),
      let P := law N B big env
      (∑p∈children B N (level N B (j+1)),
        label P f (fun Q r s xs=>readerBad B a h j p Q r s xs ∨ NumericalPrimeBands.bad p))≤
        total B P f a h j+(D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [MainMarkedRecognitionDebitCm.paid rh lo] with N paid
  intro n k h j top deg big env f a P
  have q := paid (level N B (j+1)) top n deg big env f
  have term :=
    sum_le_sum (s:=children B N (level N B (j+1))) (fun p hp=>
      label_or P f (readerBad B a h j p) (fun _ _ _ _=>NumericalPrimeBands.bad p) (mem_filter.mp hp).2)
  rw [sum_add_distrib] at term
  exact term.trans (add_le_add_right q (total B P f a h j))

end MainMarkedRecognitionUnionCm

#print axioms MainMarkedRecognitionUnionCm.bound
