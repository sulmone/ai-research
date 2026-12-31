/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedContextCodecCm
public import CofinalAuxInputCm
public import CofinalWideNumericCm
public import BitYPublicCoeff
import all BitYPublicCoeff

@[expose] public section

/-! Put the wide coefficient data in the spare Main-width tail of
each enumerated plan. The existing plan readers keep their layout. -/
noncomputable section
namespace WideEnumeratedContextPlanCm

open BitTape BitXCode BitYCost Coppersmith
open BitYPublic.Plan (Coeff Line main aux coeff coeffTree lineTree listTree mass)
open BitAuxiliaryNumberSchedule (Frame)
open BitSeedSelection.IntegerSchedule (mainDegree)
open WideAuxNumericScheduleCm (Rates auxiliary algebraicBase rationalCutoff threshold)
open TreeIO (state)

set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

structure Table where
  inverse : Coeff
  rational : Coeff
  first : Line
  tail : List Line

def Table.tree (q : Table) : T :=
  .pair (coeffTree q.inverse) (.pair (coeffTree q.rational) (.pair (lineTree q.first) (listTree q.tail)))

def coefficient (r : Rates) (z : ℚ) : Coeff :=
  if z=r.base then main (r.base/(83/100)) else aux (z/r.degree)

def internal (r : Rates) (j : Fin 25) : Line :=
  (aux (r.width (r.iter j.val)/r.degree),coefficient r (r.iter j.val),coefficient r (r.iter (j.val+1)))

def table (r : Rates) : Table :=
  ⟨main (r.base/(83/100)),aux (r.rational/r.degree),
    (aux (r.sourceWidth/r.degree),main (1024/(83/100)),coefficient r (r.iter 0)),
    List.ofFn (internal r)⟩

def value (N d : ℕ) (c : Coeff) :=
  2^(((c.1*mainDegree N+c.2.1*d)*N.size.size+c.2.2-1)/c.2.2)

def atFrame (N d : ℕ) (line : Line) : Frame :=
  ⟨value N d line.1,value N d line.2.1,value N d line.2.2⟩

theorem main_value (N d : ℕ) (x δ : ℚ) :
    value N d (main (x/δ))=BitAuxiliaryNumberSchedule.alphabet N (mainDegree N) δ x := by
  simp only [value,main,zero_mul,add_zero,mul_assoc,BitAuxiliaryNumberSchedule.alphabet]
  rw [coeff]

theorem aux_value (N d : ℕ) (x δ : ℚ) :
    value N d (aux (x/δ))=BitAuxiliaryNumberSchedule.alphabet N d δ x := by
  simp only [value,aux,zero_mul,zero_add,mul_assoc,BitAuxiliaryNumberSchedule.alphabet]
  rw [coeff]

theorem inverse_value (r : Rates) (N d : ℕ) (live : 0<N) :
    value N d (table r).inverse=algebraicBase r N := by
  change value N d (main (r.base/(83/100)))=algebraicBase r N
  rw [main_value]
  unfold BitAuxiliaryNumberSchedule.alphabet algebraicBase LatePrivateCutoffs.units
  rw [BitSeedSelection.IntegerSchedule.mainDegree_eq live]
  rfl

theorem rational_value (r : Rates) (N d : ℕ) :
    value N d (table r).rational=rationalCutoff r N d := aux_value N d r.rational r.degree

theorem threshold_value (r : Rates) (N d : ℕ) (live : 0<N) (z : ℚ) :
    value N d (coefficient r z)=threshold r N d z := by
  by_cases h : z=r.base
  · simpa only [coefficient,threshold,ite_eq_left h,table] using inverse_value r N d live
  · simpa only [coefficient,threshold,ite_eq_right h,auxiliary] using aux_value N d z r.degree

theorem first_value (r : Rates) (N d : ℕ) (live : 0<N) :
    atFrame N d (table r).first=WideAuxNumericScheduleCm.first r N d := by
  change (⟨value N d (aux (r.sourceWidth/r.degree)),value N d (main (1024/(83/100))),
    value N d (coefficient r (r.iter 0))⟩ : Frame)=
      ⟨auxiliary r N d r.sourceWidth,BitAuxiliaryNumberSchedule.alphabet N (mainDegree N) (83/100) 1024,
        threshold r N d (r.iter 0)⟩
  simp only [aux_value,main_value,threshold_value r N d live,auxiliary]

theorem internal_value (r : Rates) (N d : ℕ) (live : 0<N) (j : Fin 25) :
    atFrame N d (internal r j)=WideAuxNumericScheduleCm.frame r N d j.val := by
  change (⟨value N d (aux (r.width (r.iter j.val)/r.degree)),value N d (coefficient r (r.iter j.val)),
    value N d (coefficient r (r.iter (j.val+1)))⟩ : Frame)=
      ⟨auxiliary r N d (r.width (r.iter j.val)),threshold r N d (r.iter j.val),
        threshold r N d (r.iter (j.val+1))⟩
  simp only [aux_value,threshold_value r N d live,auxiliary]

theorem tail_value (r : Rates) (N d : ℕ) (live : 0<N) :
    (table r).tail.map (atFrame N d)=List.ofFn (fun j : Fin 25=>WideAuxNumericScheduleCm.frame r N d j.val) := by
  have pointwise : (atFrame N d ∘ internal r)=(fun j : Fin 25=>WideAuxNumericScheduleCm.frame r N d j.val) :=
    funext (internal_value r N d live)
  simp only [table,List.ofFn_eq_map,List.map_map,pointwise]

def widthTail (old : T) (r : Rates) : T :=
  .pair old.left (.pair old.right.left (.pair old.right.right (table r).tree))

def attach (q : ProbePlanNumbersCm.Query) (r : Rates) : ProbePlanNumbersCm.Query :=
  {q with tail := .pair q.tail.left (.pair (widthTail q.tail.right.left r) q.tail.right.right)}

def attachPlan (p : CofinalAuxInputCm.Plan) (r : Rates) : CofinalAuxInputCm.Plan :=
  {p with mainWidth := widthTail p.mainWidth r}

theorem attached (p : CofinalAuxInputCm.Plan) (r : Rates) :
    (attachPlan p r).main=attach p.main r := by rfl

theorem keep_main_rates (q : ProbePlanNumbersCm.Query) (r : Rates)
    (a b old : T) (before : q.tail.right.left=.pair a (.pair b old)) :
    (attach q r).tail.right.left=.pair a (.pair b (.pair old (table r).tree)) := by
  change widthTail q.tail.right.left r = _
  exact congrArg (fun t : T => widthTail t r) before

theorem keep_private_rates (q : ProbePlanNumbersCm.Query) (r : Rates) :
    (attach q r).tail.left=q.tail.left := by rfl

theorem keep_auxiliary (q : ProbePlanNumbersCm.Query) (r : Rates) :
    (attach q r).tail.right.right=q.tail.right.right := by rfl

theorem keep_wide_geometry (q : ProbePlanNumbersCm.Query) (r : Rates) :
    CofinalWideNumericCm.output (attach q r)=CofinalWideNumericCm.output q := by rfl

def getBody : T := T.arg.snd.snd.snd.snd.fst.snd.snd.snd
def getProgram : T := .pair (getBody.mk (.literal (.bit true))) .nil
def get := TreeIO.body getProgram

theorem selected (q : ProbePlanNumbersCm.Query) (r : Rates) :
    Call getProgram (ProbePlanNumbersCm.saved (attach q r))
      (.pair (table r).tree (.bit true)) 12 := by
  apply Call.body
  let env := TreeIO.frame (getBody.mk (.literal (.bit true))) (ProbePlanNumbersCm.saved (attach q r)) .nil
  have inTape : Within .arg env (ProbePlanNumbersCm.saved (attach q r)) 2 := .arg
  exact (inTape.right.right.right.right.left.right.right.right.mk Within.literal)

theorem read_plan (q : ProbePlanNumbersCm.Query) (r : Rates) :
    get.Exec (state (ProbePlanNumbersCm.saved (attach q r)) true)
      (state (table r).tree true)
      (TreeIO.bill getProgram (ProbePlanNumbersCm.saved (attach q r)) (table r).tree true 12) :=
  TreeIO.one (selected q r)

def selectedRates (q : ProbePlanNumbersCm.Query) (reserve : ℚ) : Rates :=
  ⟨ScheduledThresholdCm.coefficient q.a q.b,reserve,1029/1000⟩

theorem selected_geometry (q : ProbePlanNumbersCm.Query) (reserve : ℚ) (bound : 3*q.a≤4*q.b) :
    let r := selectedRates q reserve
    CofinalWideNumericCm.degree (attach q r)=
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) q.N ∧
    CofinalWideNumericCm.height (attach q r)=AuxiliaryPrintedScales.height
      (RetimedWideGeometryCm.degreeRate r.base) q.N ∧
    CofinalWideNumericCm.base (attach q r)=algebraicBase r q.N :=
  CofinalWideNumericCm.geometry (attach q (selectedRates q reserve)) bound

theorem decoded_index (q : ProbePlanNumbersCm.Query) (r : Rates) (padding budget cutoff : ℕ) :
    let packed := BitYBatch.pack (PlannedCompactSetupCm.index (attach q r) padding) budget
    ∃ work, EnumeratedScheduleCm.block.Exec (Compact.source q.N packed cutoff)
      (FreshSetupBootCm.configured q.N packed cutoff (ProbePlanNumbersCm.saved (attach q r))) work :=
  EnumeratedScheduleCm.exec q.N (PlannedCompactSetupCm.schedulePlan (attach q r)) padding budget cutoff

theorem not_fixed_for_all_slack (r : Rates) (above : Coppersmith.b_copp<(r.base:ℝ)) :
    ∃ slack : ℝ,0<slack ∧ ¬2*(r.base:ℝ)<C_m+slack/4 := by
  let slack := 4*((r.base:ℝ)-Coppersmith.b_copp)
  have pos : 0<slack := by unfold slack; linarith only [above]
  have scale : 2*Coppersmith.b_copp=C_m := by unfold Coppersmith.b_copp; ring
  exact ⟨slack,pos,by unfold slack; linarith only [scale,above]⟩

end WideEnumeratedContextPlanCm

#print axioms WideEnumeratedContextPlanCm.read_plan
#print axioms WideEnumeratedContextPlanCm.tail_value

#print axioms WideEnumeratedContextPlanCm.decoded_index

#print axioms WideEnumeratedContextPlanCm.not_fixed_for_all_slack
