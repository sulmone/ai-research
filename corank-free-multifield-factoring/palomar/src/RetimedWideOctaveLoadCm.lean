/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideChildExchangeCm
public import RetimedWideMarkedChildMassCm

@[expose] public section

/-! The literal parent weights stay on the incoming incidences.
A deterministic envelope for each complete octave applies the
same-field band observation on the actual marked child word. -/
noncomputable section
namespace RetimedWideOctaveLoadCm

open Filter Real Finset FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryActualIncidence (carrier)
open MainParentChildIncidences (tapeForm)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 7300000

def load {n q : ℕ} (p y M V Y P Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (xs : List (Option ℤ)) (w : ℕ→ℝ) : ℝ :=
  ∑ l∈CompleteBandMoment.band P,∑ a∈range l,w l*
    RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) f xs (carrier p y M V Q r) Y l a q s.val

def count {n q e : ℕ} (p y M V Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (xs : List (Option ℤ)) (o : Request e) : ℝ :=
  ∑ v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
    (test o).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))

theorem envelope {n q p y M V Q r e e' P : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (s : ZMod q)
    (ad : admissible q Q r s) (lo : 2^e'≤P) (hi : 2*P≤2^e) (w : ℕ→ℝ)
    (C : ℝ) (C0 : 0≤C) (cap : ∀ l∈CompleteBandMoment.band P, w l≤C) :
    let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
    load p y M V (2^e') P Q r f s xs w ≤ C*count p y M V Q r f s xs o.ask := by
  intro o
  let I := fun l a => RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) f xs
    (carrier p y M V Q r) (2^e') l a q s.val
  have bound := AuxiliaryActualIncidence.bandBound (by norm_num : (0:ℝ)<1) f xs s ad
    (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩) (fun _=>True) (p:=p) (y:=y) (M:=M) (V:=V)
  have paid : (∑l∈CompleteBandMoment.band P,∑a∈range l,I l a)≤count p y M V Q r f s xs o.ask := by
    simpa only [Finset.filter_true,one_mul,I,RetimedWideChildExchangeCm.incidence,count,o] using bound
  unfold load
  calc
    _ ≤ ∑ l∈CompleteBandMoment.band P,∑ a∈range l,C*I l a :=
      sum_le_sum (fun l hl=>sum_le_sum (fun a _=>mul_le_mul_of_nonneg_right (cap l hl) (Nat.cast_nonneg _)))
    _ = C*(∑l∈CompleteBandMoment.band P,∑a∈range l,I l a) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left paid C0

theorem nonnegative {n q : ℕ} (p y M V Y P Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (xs : List (Option ℤ)) (w : ℕ→ℝ)
    (w0 : ∀ l∈CompleteBandMoment.band P,0≤w l) : 0≤load p y M V Y P Q r f s xs w :=
  sum_nonneg (fun l hl=>sum_nonneg (fun _ _=>mul_nonneg (w0 l hl) (Nat.cast_nonneg _)))

theorem energy {n q y M V p e e' P : ℕ} [Fact q.Prime]
    (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (lo : 2^e'≤P) (hi : 2*P≤2^e) (w : ℕ→ℝ) (C T : ℝ) (C0 : 0≤C)
    (weights : ∀ l∈CompleteBandMoment.band P,0≤w l)
    (cap : ∀ l∈CompleteBandMoment.band P,w l≤C)
    (bound : let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      markedMean (q:=q) u M f (fun Q r s xs=>(count p y M V Q r (f Q r) s xs o.ask)^2)≤(T/(q:ℝ))^2) :
    markedMean (q:=q) u M f (fun Q r s xs=>(load p y M V (2^e') P Q r (f Q r) s xs w)^2)≤
      (C*T/(q:ℝ))^2 := by
  let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
  have cmp := orderedOnMarks (q:=q) u M f
    (fun Q r s xs=>(load p y M V (2^e') P Q r (f Q r) s xs w)^2)
    (fun Q r s xs=>C^2*(count p y M V Q r (f Q r) s xs o.ask)^2) (by
      intro Q _ r _ s xs mark
      have h := envelope (f Q r) xs s mark.1 lo hi w C C0 cap (p:=p) (y:=y) (M:=M) (V:=V)
      exact (pow_le_pow_left₀ (nonnegative p y M V (2^e') P Q r (f Q r) s xs w weights)
        h 2).trans_eq (by ring))
  rw [scaleOnMarks] at cmp
  exact cmp.trans ((mul_le_mul_of_nonneg_left bound (sq_nonneg C)).trans_eq (by ring))

theorem aggregate {ι : Type} {n q M : ℕ} [NeZero q] (J : Finset ι)
    (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (L : ι→ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (C : ℝ)
    (energy : ∀ i∈J,markedMean u M f (fun Q r s xs=>(L i Q r s xs)^2)≤(C/(q:ℝ))^2) :
    markedMean u M f (fun Q r s xs=>(∑i∈J,L i Q r s xs)^2)≤((J.card:ℝ)*C/(q:ℝ))^2 := by
  let g := fun Q r s xs=>∑ i∈J,(L i Q r s xs)^2
  have b := orderedOnMarks u M f _ (fun Q r s xs=>(J.card:ℝ)*g Q r s xs)
    (fun Q _ r _ s xs _=>sq_sum_le_card_mul_sum_sq (s:=J) (f:=fun i=>L i Q r s xs))
  rw [scaleOnMarks] at b
  have sum := AuxiliaryChildDebit.sumOnMarks (M:=M) u f J (fun i Q r s xs=>(L i Q r s xs)^2)
  change markedMean u M f g=∑ i∈J,markedMean u M f (fun Q r s xs=>(L i Q r s xs)^2) at sum
  rw [sum] at b
  have upper := mul_le_mul_of_nonneg_left (sum_le_sum energy) (Nat.cast_nonneg (α:=ℝ) J.card)
  exact b.trans (upper.trans_eq (by simp only [sum_const,nsmul_eq_mul]; ring))

end RetimedWideOctaveLoadCm

#print axioms RetimedWideOctaveLoadCm.envelope
#print axioms RetimedWideOctaveLoadCm.energy
#print axioms RetimedWideOctaveLoadCm.aggregate
