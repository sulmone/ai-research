module

public import RetimedMainFloorRateCm
public import Batteries.Tactic.OpenPrivate
import all RetimedMainFloorRateCm

@[expose] public section

/-! Pay the exact ordinary Main floor at its literal quota exponent. -/
noncomputable section
namespace RetimedMainFloorSharpRateCm

open Filter Real
open BitXCode (T)
open BitYBackend (Rate)
open FifthOwnRationalPopulation (timeTop)
open RetimedMainFloorOverrideCm (rational)
open RetimedMainFloorRateCm (Rate0 rational_rate algebraic_rate)
open RetimedMainFloorOrdinaryCm (quota rawFare reportFare price fixed)
open private trialWork_rate from RetimedMainFloorRateCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

theorem units_rate {X : ℕ → Type} {b : ℚ} (positive : (0 : ℝ) < b) :
    Rate (X:=X) (b : ℝ) (fun N _ => LatePrivateCutoffs.units b N) := by
  refine ⟨positive.le,?_⟩
  intro η hp
  have h := (LatePrivateCutoffs.units_limit positive).eventually (gt_mem_nhds (lt_add_of_pos_right (b : ℝ) hp))
  filter_upwards [h,timeTop.eventually_gt_atTop 0] with N below time
  intro _
  rw [←Real.exp_log (show 0 < (LatePrivateCutoffs.units b N : ℝ) by unfold LatePrivateCutoffs.units; positivity)]
  exact Real.exp_le_exp.mpr ((div_lt_iff₀ time).mp below).le

theorem exact_floor (entry : T) {U W : ℕ → ℕ} (span : Rate0 U) (stack : Rate0 W)
    {B : ℚ} (positive : (0 : ℝ) < (B - 1/100000 : ℚ)) :
    Rate (X := fun _ => Unit) ((B - 1/100000 : ℚ) : ℝ)
      (fun N _ => price entry N (U N) (W N) (rational N) (LatePrivateCutoffs.units B N) B +
        fixed entry (W N)) := by
  have q := units_rate (X := fun _ => Unit) positive
  have bp : (0 : ℝ) < B := by push_cast at positive; norm_num at positive; linarith
  have fix : Rate0 (fun N => fixed entry (W N)) := ((stack.add (Rate.c 1)).add (Rate.c 2)).pow _
  have unit : Rate0 (fun N => RetimedMainFloorOrdinaryCm.unit entry N (U N)) :=
    ((Rate.bits.add span).add (Rate.c 2)).pow _
  have raw : Rate0 (fun N => rawFare entry N (U N) (rational N)) :=
    (trialWork_rate entry span).add (unit.left rational_rate)
  have alg : Rate0 (fun N => reportFare entry N (U N) (LatePrivateCutoffs.units B N)) :=
    unit.left (algebraic_rate bp)
  have overhead := (Rate.c 3 : Rate0 (fun _ => 3)).left fix
  have budget := ((fix.widen q.sign).add (((q.add ((Rate.c 1).widen q.sign)).right fix).add
    ((q.right raw).add ((q.right alg).add (q.right overhead))))).add (fix.widen q.sign)
  apply budget.mono
  apply Eventually.of_forall
  intro N _
  change _ ≤ (fixed entry (W N) + ((quota B N + 1) * fixed entry (W N) +
    (quota B N * rawFare entry N (U N) (rational N) +
      (quota B N * reportFare entry N (U N) (LatePrivateCutoffs.units B N) +
        quota B N * (3 * fixed entry (W N)))))) + fixed entry (W N)
  unfold price BitTape.Private.Source.bill
  simp only [Nat.zero_add,Nat.one_mul]
  rw [show fixed entry (W N)+2*fixed entry (W N)=3*fixed entry (W N) by omega]
  omega

end RetimedMainFloorSharpRateCm

#print axioms RetimedMainFloorSharpRateCm.exact_floor
