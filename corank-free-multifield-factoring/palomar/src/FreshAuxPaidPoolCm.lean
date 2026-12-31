/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxPaidSlotCm

@[expose] public section

/-! Bound the missed-target event for the actual repeated fresh reader.
Early exits from one slot leave a fresh suffix for the next slot. -/
noncomputable section
namespace FreshAuxPaidPoolCm

open BitTape Real Filter IntegerInputScales FiniteExpectation
open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology

set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

def pool (slot : Reader A) : ℕ → Reader (List A)
  | 0 => .done []
  | n+1 => slot.bind fun a => (pool slot n).bind fun rest => .done (a :: rest)

theorem all_bad (slot : Reader A) (bad : A → Prop) (n : ℕ) :
    (pool slot n).mean (fun xs => if ∀ x ∈ xs, bad x then (1:ℝ) else 0) =
      (slot.mean (fun x => if bad x then (1:ℝ) else 0))^n := by
  induction n with
  | zero => simp [pool, Reader.mean]
  | succ n ih =>
    rw [pool, mean_bind]
    simp only [mean_bind, Reader.mean, List.mem_cons, forall_eq_or_imp, pow_succ]
    rw [mul_comm, ←Reader.mean_mul]
    apply congrArg slot.mean
    funext a
    by_cases hit : bad a
    · simp only [hit, ite_true, true_and, one_mul]
      exact ih
    · simp [hit, Reader.mean_const]

theorem complementary (slot : Reader A) (hit : A → Prop) :
    slot.mean (fun x => if ¬hit x then (1:ℝ) else 0) =
      1-slot.mean (fun x => if hit x then (1:ℝ) else 0) := by
  have both : slot.mean (fun x => if ¬hit x then (1:ℝ) else 0) +
      slot.mean (fun x => if hit x then (1:ℝ) else 0) = 1 := by
    rw [←Reader.mean_add]
    calc
      _ = slot.mean (fun _ => 1) := by
        apply congrArg slot.mean
        funext x
        by_cases yes : hit x <;> simp [yes]
      _ = _ := slot.mean_const 1
  linarith only [both]

theorem amplify {η : ℚ} {loss : ℝ} (positive : 0 < (η : ℝ)) (gap : loss < (η : ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, p≤1 → exp (-(loss*H N)) ≤ p →
      (1-p)^LatePrivateCutoffs.units η N ≤ exp (-(K*H N)) := by
  let d := ((η:ℝ)-loss)/2
  have dp : 0 < d := by dsimp only [d]; linarith only [gap]
  have low : loss+d < (η:ℝ) := by dsimp only [d]; linarith only [gap]
  filter_upwards [(LatePrivateCutoffs.units_limit positive).eventually (Ioi_mem_nhds low),
    timeTop.eventually_gt_atTop 0, timeTop.eventually_ge_atTop (2*K/d^2)]
    with N scale Hp big
  intro p p1 floor
  let count := LatePrivateCutoffs.units η N
  have countPos : 0 < (count:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have slots : exp ((loss+d)*H N) ≤ (count:ℝ) := by
    rw [←exp_log countPos, exp_le_exp]
    exact ((lt_div_iff₀ Hp).mp scale).le
  have mass : exp (d*H N) ≤ (count:ℝ)*p := by
    have multiplied := mul_le_mul slots floor (exp_pos _).le countPos.le
    rw [←exp_add] at multiplied
    rw [show d*H N = (loss+d)*H N + -(loss*H N) by ring]
    exact multiplied
  have growth : K*H N ≤ exp (d*H N) := by
    have kd := (div_le_iff₀ (sq_pos_of_pos dp)).mp big
    have qm := quadratic_le_exp_of_nonneg (mul_nonneg dp.le Hp.le)
    have scaled := mul_le_mul_of_nonneg_right kd Hp.le
    have squarePay : K*H N ≤ (d*H N)^2/2 := by
      nlinarith only [scaled]
    exact squarePay.trans (by linarith only [qm, mul_nonneg dp.le Hp.le])
  have each : 1-p ≤ exp (-p) := by linarith only [add_one_le_exp (-p)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr p1) each _).trans ?_
  rw [←exp_nat_mul, exp_le_exp]
  have paid := growth.trans mass
  linarith only [paid]

private theorem expectation_le_one (reader : Reader A) (f : A → ℝ) (bound : ∀ x, f x ≤ 1) :
    reader.mean f ≤ 1 := by
  induction reader with
  | done x => exact bound x
  | draw l r left right =>
    change (l.mean f+r.mean f)/2 ≤ 1
    linarith only [left,right]

def hit (test : FreshAuxReachedLawCm.Raw → Prop) (output : Option FreshAuxReachedLawCm.Raw) : Prop :=
  ∃ row, output = some row ∧ test row

private theorem same_indicator (p : Prop) (left right : Decidable p) :
    @ite ℝ p left 1 0 = @ite ℝ p right 1 0 :=
  congrArg (fun d => @ite ℝ p d 1 0) (Subsingleton.elim _ _)

theorem reader_miss (rh : RiemannHypothesis) {δ margin : ℝ} (dp : 0 < δ) (mp : 0 < margin)
    {η : ℚ} (positive : 0 < (η:ℝ))
    (lift : Coppersmith.eta_copp-3*margin/8 ≤ (η:ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ room : 0 < FifthIncoming.envSize (AuxiliaryPrintedScales.height δ N),
      ∀ [NeZero N] (n : ℕ) (bits : 0 < N.size)
        (test : FreshAuxReachedLawCm.Raw → Prop)
        (_correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime),
        exp (-((Coppersmith.eta_copp-7*margin/16)*H N)) ≤
          (OriginalFieldLaw.joint (PhysicalUnmarkedLaw.rational (AuxiliaryPrintedScales.height δ N) room)
            (fun _ => SharedRootDrawCm.coefficientLaw N n bits)).mean
              (fun x => if test (x.1,x.2) then (1:ℝ) else 0) →
        (pool (FreshAuxReachedLawCm.reader N (AuxiliaryPrintedScales.height δ N) n)
          (LatePrivateCutoffs.units η N)).mean
            (fun xs => if ∀ x ∈ xs, ¬hit test x then (1:ℝ) else 0) ≤ exp (-(K*H N)) := by
  let loss := Coppersmith.eta_copp-13*margin/32
  have gap : loss < (η:ℝ) := by dsimp only [loss]; linarith only [lift,mp]
  filter_upwards [FreshAuxPaidSlotCm.eventual rh dp mp, amplify positive gap K] with N paid amplified
  obtain ⟨room, paid⟩ := paid
  refine ⟨room, ?_⟩
  intro inst n bits test correct floor
  let slot := FreshAuxReachedLawCm.reader N (AuxiliaryPrintedScales.height δ N) n
  let score := fun x => if test x then (1:ℝ) else 0
  have bounds : ∀ x, score x ≤ 1 := fun x => by unfold score; split <;> norm_num
  have reached := paid n bits correct score bounds floor
  have value : (fun x => x.elim 0 score) = fun x => if hit test x then (1:ℝ) else 0 := by
    funext output
    rcases output with (_ | row)
    · simp [hit]
    · simp [hit, score]
  rw [value] at reached
  let count := LatePrivateCutoffs.units η N
  let missed := fun xs : List (Option FreshAuxReachedLawCm.Raw) =>
    @ite ℝ (∀ x ∈ xs, ¬ hit test x)
      (@List.decidableBAll _ (fun x => ¬ hit test x) (fun _ => Classical.propDecidable _) xs) 1 0
  have agreement : (fun xs : List (Option FreshAuxReachedLawCm.Raw) =>
      if ∀ x ∈ xs, ¬hit test x then (1:ℝ) else 0) = missed := by
    funext xs
    unfold missed
    apply same_indicator
  calc
    _ = (pool slot count).mean missed := congrArg (pool slot count).mean agreement
    _ = (slot.mean (fun x => @ite ℝ (¬hit test x) (Classical.propDecidable _) 1 0))^count :=
      all_bad slot (fun x => ¬hit test x) count
    _ = (1-slot.mean (fun x => if hit test x then (1:ℝ) else 0))^count := by
      have fuse : slot.mean (fun x => @ite ℝ (¬hit test x) (Classical.propDecidable _) 1 0) =
          slot.mean (fun x => if ¬hit test x then (1:ℝ) else 0) := by
        apply congrArg slot.mean
        funext x
        apply same_indicator
      exact congrArg (fun x : ℝ => x^count) (fuse.trans (complementary slot (hit test)))
    _ ≤ _ := amplified _ (expectation_le_one slot _ (fun x => by split <;> norm_num)) reached

#print axioms FreshAuxPaidPoolCm.reader_miss

end FreshAuxPaidPoolCm
