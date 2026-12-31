module

public import RetimedWideCarrierCm
public import WideAuxHandoffCm
public import Batteries.Tactic.OpenPrivate
import all BitAuxiliaryNumberSchedule

@[expose] public section

/-! Apply the retimed carrier law at the exact numerals on the mounted
source and internal frames. -/
noncomputable section
namespace WideAuxCarrierMountCm

open Filter BitTape.Public
open WideAuxNumericScheduleCm (Rates mount first frame threshold)
open RetimedWideGeometryCm (degreeRate rationalCap)
open private alphabet_value from BitAuxiliaryNumberSchedule

set_option autoImplicit false
set_option maxRecDepth 26500
set_option maxHeartbeats 6000000

abbrev actualDegree (r : Rates) (N : ℕ) := ActualFieldDegree.degree (degreeRate r.base) N
abbrev actualHeight (r : Rates) (N : ℕ) := AuxiliaryPrintedScales.height (degreeRate r.base) N

private theorem first_limit {N : ℕ} (r : Rates) (d : ℕ) (pos : 0 < N) :
    (first r N d).parent = AuxiliaryPrintedScales.alphabet (83/100) RetimedWideGeometryCm.sourceCap N := by
  unfold first AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits AuxiliaryPrintedScales.time
  rw [alphabet_value,BitSeedSelection.IntegerSchedule.mainDegree_eq pos]
  norm_num [RetimedWideGeometryCm.sourceCap,FifthWindowCase.mainDegree]

theorem source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (r : Rates)
    (lo : (95/100 : ℝ) ≤ r.base) (hi : (r.base : ℝ) ≤ 24/25)
    (ε0 : 0 ≤ (r.reserve : ℝ)) (εHi : (r.reserve : ℝ) ≤ 1/10000)
    (rad : (r.rational : ℝ) = rationalCap) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Field N, f.d = actualDegree r N → f.S.height = actualHeight r N →
      ∀ p : ℕ, 0 < p → p ≤ (mount r f).field.S.first.parent →
      let c := mount r f
      AuxiliaryOriginalMoment.avg 1 c.field.S.height
        (AuxiliaryActualRationalLaw.failures 1 p c.rational c.field.S.height c.field.S.first.width) ≤
        16 * Real.exp (-((1/2 : ℝ)*IntegerInputScales.H N)) := by
  filter_upwards [RetimedWideCarrierCm.source rh grh lo hi ε0 εHi,eventually_gt_atTop (0 : ℕ)] with N good pos
  intro f degree height p pPos cap c
  change p ≤ (first r N f.d).parent at cap
  rw [first_limit r f.d pos] at cap
  change AuxiliaryOriginalMoment.avg 1 f.S.height
    (AuxiliaryActualRationalLaw.failures 1 p (WideAuxNumericScheduleCm.rationalCutoff r N f.d) f.S.height
      (WideAuxNumericScheduleCm.auxiliary r N f.d r.sourceWidth)) ≤ _
  rw [height,WideAuxHandoffCm.cutoff _ degree rad,WideAuxHandoffCm.alphabet _ degree,r.sourceWidth_real rad]
  exact good p pPos cap

theorem internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (r : Rates)
    (lo : (95/100 : ℝ) ≤ r.base) (ε0 : 0 ≤ (r.reserve : ℝ)) (rad : (r.rational : ℝ) = rationalCap) (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Field N, f.d = actualDegree r N → f.S.height = actualHeight r N →
      ∀ q : ℕ, ∀ prime : q.Prime, (mount r f).field.S.base < q → q ≤ (frame r N f.d i).parent →
      let c := mount r f
      letI : NeZero q := ⟨prime.ne_zero⟩
      AuxiliaryOriginalMoment.avg q c.field.S.height
        (AuxiliaryActualRationalLaw.failures q 1 c.rational c.field.S.height (frame r N f.d i).width) ≤
        16 * Real.exp (-((1/2 : ℝ)*IntegerInputScales.H N)) := by
  have above : r.base ≤ r.iter i := by cases i <;> exact le_max_left _ _
  have above' : (r.base : ℝ) ≤ (r.iter i : ℝ) := by exact_mod_cast above
  filter_upwards [RetimedWideCarrierCm.internal rh grh lo ε0 above'] with N good
  intro f degree height q prime floor cap c
  let nonzero : NeZero q := ⟨prime.ne_zero⟩
  change WideAuxNumericScheduleCm.algebraicBase r N < q at floor
  change q ≤ threshold r N f.d (r.iter i) at cap
  by_cases same : r.iter i = r.base
  · exact ((not_le_of_gt floor) (by simpa [threshold,same] using cap)).elim
  · rw [threshold,ite_eq_right same,WideAuxHandoffCm.alphabet _ degree] at cap
    change AuxiliaryOriginalMoment.avg q f.S.height
      (AuxiliaryActualRationalLaw.failures q 1 (WideAuxNumericScheduleCm.rationalCutoff r N f.d) f.S.height
        (WideAuxNumericScheduleCm.auxiliary r N f.d (r.width (r.iter i)))) ≤ _
    rw [height,WideAuxHandoffCm.cutoff _ degree rad,WideAuxHandoffCm.alphabet _ degree,r.width_real]
    exact good q prime floor cap

end WideAuxCarrierMountCm

#print axioms WideAuxCarrierMountCm.source
#print axioms WideAuxCarrierMountCm.internal
