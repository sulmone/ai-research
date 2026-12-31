module

public import MainRetimedCutRecurrenceCm
public import RetimedMainSigmaFrameCm
public import BitYNumberLevel
public import Batteries.Tactic.OpenPrivate
import all BitYNumberLevel
import all BitAuxiliaryNumberSchedule
import all BitSeedSelection

@[expose] public section

/-! Compute the Main MainRetimedCutRecurrenceCm.level exponent from the literal binary input and
cofinal floor coefficients. Every iteration is charged on the tape. -/
noncomputable section
namespace MainLevelTapeNumbersCm

open BitXCode BitYFeasible BitYSeed
open FifthWindowCase (timeBits topBits baseBits)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (stop)
open private ceil_cast from BitAuxiliaryNumberSchedule
open ScheduledThresholdCm (coefficient exponent)
open private mainLevel_eq mainTime_eq from BitSeedSelection
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3800000

structure Input where
  N : ℕ
  a : ℕ
  b : ℕ
  j : ℕ
  live : 0<N
  den : 0<b
  baseLe : a≤b
  indexLe : j≤N.size.size+6

def config (s : Input) : T := .pair (num s.N) (.pair (num s.a) (num s.b))
def input (s : Input) : T := .pair (config s) (num s.j)
def room (s : Input) := s.N.size+s.a.size+s.b.size+s.j.size

def B (s : Input) := coefficient s.a s.b

theorem B_nonneg (s : Input) : 0 ≤ B s := by unfold B coefficient; positivity

theorem B_le (s : Input) : B s ≤ 1 := by
  unfold B coefficient
  exact (div_le_one (Nat.cast_pos.mpr s.den)).mpr (by exact_mod_cast s.baseLe)

def stockInterior : ℚ := (1+(5001/10000)/(359/415))*(83/100:ℚ)⁻¹^3+1/1000000000

def stockStep (N i : ℕ) := FifthHighBoxes.nextBits N i

def next (s : Input) (i prev : ℕ) :=
  if i≤5 then stockStep s.N prev else MainRetimedCutRecurrenceCm.step s.N (B s) prev
    (BitPrivateNumberSchedule.high s.N prev)

theorem next_eq (s : Input) (i : ℕ) :
    next s i (MainRetimedCutRecurrenceCm.level s.N (B s) i) = MainRetimedCutRecurrenceCm.level s.N (B s) (i+1) := by
  unfold next MainRetimedCutRecurrenceCm.level
  by_cases small : i≤5
  · rw [ite_eq_left small,ite_eq_left (by omega : i≤6),ite_eq_left (by omega : i+1≤6)]
    rfl
  · rw [ite_eq_right small]
    by_cases edge : i=6
    · subst i
      rw [ite_eq_left (by decide : (6:ℕ)≤6),ite_eq_right (by decide : ¬(6:ℕ)+1≤6)]
      rfl
    · have h : ¬i≤6 := by omega
      rw [ite_eq_right h,ite_eq_right (by omega : ¬i+1≤6),show i+1-6=(i-6)+1 by omega,
        Function.iterate_succ_apply']

def cap (N : ℕ) := N.size+100*(timeBits N+1)

private theorem floor_bound (s : Input) : MainRetimedCutRecurrenceCm.base s.N (B s) ≤ 2*timeBits s.N+1 := by
  unfold MainRetimedCutRecurrenceCm.base
  apply Nat.ceil_le.mpr
  have h := mul_le_mul_of_nonneg_right (B_le s) (Nat.cast_nonneg (α:=ℚ) (timeBits s.N))
  push_cast
  linarith only [h,Nat.cast_nonneg (α:=ℚ) (timeBits s.N)]

private theorem stop_bound (N : ℕ) : stop N ≤ 2*timeBits N+1 := by
  unfold stop MainRetimedCutRecurrenceCm.base
  apply Nat.ceil_le.mpr
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℚ) (timeBits N)]

private theorem stock_bound (N : ℕ) : baseBits N ≤ 2*timeBits N+1 := by
  unfold baseBits
  apply Nat.ceil_le.mpr
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (timeBits N)]

private theorem next_bound (s : Input) (i prev : ℕ) (small : prev≤cap s.N) : next s i prev ≤ cap s.N := by
  have b := floor_bound s
  have stopFit := stop_bound s.N
  have stockFit := stock_bound s.N
  have bound : 2*timeBits s.N+1≤cap s.N := by unfold cap; omega
  have cap' : (100:ℚ)*(timeBits s.N+1)≤cap s.N := by unfold cap; push_cast; linarith only [Nat.cast_nonneg (α:=ℚ) s.N.size]
  have capR : (100:ℝ)*(timeBits s.N+1)≤cap s.N := by unfold cap; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) s.N.size]
  have rq : (prev:ℚ)≤cap s.N := by exact_mod_cast small
  have rr : (prev:ℝ)≤cap s.N := by exact_mod_cast small
  have bq : (MainRetimedCutRecurrenceCm.base s.N (B s):ℚ)≤2*(timeBits s.N:ℚ)+1 := by exact_mod_cast b
  have br : (baseBits s.N:ℝ)≤2*(timeBits s.N:ℝ)+1 := by exact_mod_cast stockFit
  unfold next
  split
  · unfold stockStep FifthHighBoxes.nextBits ShortDescent.proposed
    apply max_le (stockFit.trans bound)
    apply Nat.ceil_le.mpr
    norm_num [FifthWindowCase.interior]
    linarith only [capR,rr,br,Nat.cast_nonneg (α:=ℝ) (timeBits s.N)]
  · unfold MainRetimedCutRecurrenceCm.step
    split
    · exact b.trans bound
    · apply max_le (stopFit.trans bound)
      unfold MainRetimedCutRecurrenceCm.proposal
      split <;> apply Nat.ceil_le.mpr <;> norm_num [MainRetimedCutRecurrenceCm.interior] <;>
        linarith only [cap',rq,bq,Nat.cast_nonneg (α:=ℚ) (timeBits s.N)]

theorem level_bound (s : Input) (i : ℕ) : MainRetimedCutRecurrenceCm.level s.N (B s) i ≤ cap s.N := by
  induction i with
  | zero =>
    change topBits s.N ≤ cap s.N
    exact (Nat.le_of_succ_le (LateInternalCutoffCost.topPlus s.live)).trans (Nat.le_add_right _ _)
  | succ i ih => rw [←next_eq]; exact next_bound s i _ ih

section Arithmetic
variable {S : Type} {src : S→T} {w n x f : S→ℕ}

private theorem proposal_fast (t : Bounded src w n) (old : Bounded src w x)
    (floor : Bounded src w f) (offset theta : ℚ) (offsetPos : 0≤offset) (thetaPos : 0≤theta) :
    Bounded src w (fun s => ⌈((5001/10000:ℚ)*x s+(5099/10000:ℚ)*f s+offset*n s)/theta⌉₊) :=
  ((((Fraction.const (5001/10000) (by norm_num)).mul (.nat old)).add
    ((Fraction.const (5099/10000) (by norm_num)).mul (.nat floor))).add
    ((Fraction.const offset offsetPos).mul (.nat t)) |>.div theta thetaPos).ceil

end Arithmetic

private theorem configFast : Fast input room config := Fast.input.left
private theorem argN : Num input room Input.N := ⟨Small.scale.mono (fun s => by unfold room; omega),configFast.left⟩
private theorem argA : Num input room Input.a := ⟨Small.scale.mono (fun s => by unfold room; omega),configFast.right.left⟩
private theorem argB : Num input room Input.b := ⟨Small.scale.mono (fun s => by unfold room; omega),configFast.right.right⟩
private theorem argJ : Num input room Input.j := ⟨Small.scale.mono (fun s => by unfold room; omega),Fast.input.right⟩

private theorem timeFast : Bounded input room (fun s => timeBits s.N) :=
  ⟨BitYParameters.time_fast argN Input.live,BitYParameters.time_small argN Input.live⟩

private theorem rounded (a b : Input → ℕ) (A : Num input room a) (D : Num input room b)
    (positive : ∀ s, 0<b s) : Num input room (fun s => MainRetimedCutRecurrenceCm.base s.N (coefficient (a s) (b s))) := by
  let den := (Num.const 83).mul D
  let div := ((Num.const 100).mul A).mul timeFast.num
  exact (((div.add den).sub (.const 1)).div den).eq fun s =>
    ScheduledThresholdCm.exponent_eq s.N (a s) (b s) (positive s)

private theorem floorFast : Bounded input room (fun s => MainRetimedCutRecurrenceCm.base s.N (B s)) :=
  ⟨rounded Input.a Input.b argA argB Input.den,
    (((Small.const 2).mul timeFast.small).add (.const 1)).mono floor_bound⟩

private theorem stopFast : Bounded input room (fun s => stop s.N) :=
  ⟨rounded (fun _ => 969) (fun _ => 1000) (.const _) (.const _) (fun _ => by decide),
    (((Small.const 2).mul timeFast.small).add (.const 1)).mono (fun s => stop_bound s.N)⟩

private theorem stockFast : Bounded input room (fun s => baseBits s.N) :=
  ⟨(rounded (fun _ => 9614997) (fun _ => 10000000) (.const _) (.const _) (fun _ => by decide)).eq (fun s => by
    unfold MainRetimedCutRecurrenceCm.base coefficient baseBits
    rw [← ceil_cast,Rat.cast_div,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
    norm_num),(((Small.const 2).mul timeFast.small).add (.const 1)).mono (fun s => stock_bound s.N)⟩

private theorem thresholdFast : Num input room (fun s => NativeLateMainSchedule.threshold s.N) := by
  apply ((BitYSeed.root (BitYSeed.main argN)).mul timeFast.num).eq
  intro s
  rw [BitSeedSelection.IntegerSchedule.mainDegree_eq s.live,BitSeedSelection.IntegerSchedule.ceilSqrt_eq]
  rfl

private theorem capSmall : Small room (fun s => cap s.N) :=
  argN.width.add ((Small.const 100).mul (timeFast.small.add (.const 1)))

private theorem jSmall : Small room Input.j :=
  ((argN.width.bits).add (.const 6)).mono Input.indexLe

private theorem nextFast {S : Type} {e : S → T} {w : S → ℕ} (q : S → Input)
    (source : Fast e w (fun s => input (q s))) (k v : S → ℕ)
    (index : Num e w k) (prior : Bounded e w v) (scale : ∀ s, w s = room (q s)) :
    Num e w (fun s => next (q s) (k s) (v s)) := by
  obtain rfl := funext scale
  have t : Bounded e (fun u => room (q u)) (fun s => timeBits (q s).N) :=
    ⟨timeFast.num.bind q source,timeFast.small.pull q⟩
  have b : Bounded e (fun u => room (q u)) (fun s => MainRetimedCutRecurrenceCm.base (q s).N (B (q s))) :=
    ⟨floorFast.num.bind q source,floorFast.small.pull q⟩
  have g : Bounded e (fun u => room (q u)) (fun s => stop (q s).N) :=
    ⟨stopFast.num.bind q source,stopFast.small.pull q⟩
  have c : Bounded e (fun u => room (q u)) (fun s => baseBits (q s).N) :=
    ⟨stockFast.num.bind q source,stockFast.small.pull q⟩
  have threshold := thresholdFast.bind q source
  have old := c.max (proposal_fast t prior c stockInterior (61/50) (by norm_num [stockInterior]) (by norm_num))
  have newHigh := g.max (proposal_fast t prior b MainRetimedCutRecurrenceCm.interior (61/50) (by norm_num [MainRetimedCutRecurrenceCm.interior]) (by norm_num))
  have newLow := g.max (proposal_fast t prior b MainRetimedCutRecurrenceCm.interior (69/20) (by norm_num [MainRetimedCutRecurrenceCm.interior]) (by norm_num))
  apply (index.branch (.const 5) old.num (prior.num.branch g.num b.num
    (prior.num.branch threshold newLow.num newHigh.num))).eq
  intro s
  unfold next stockStep FifthHighBoxes.nextBits ShortDescent.proposed MainRetimedCutRecurrenceCm.step
    MainRetimedCutRecurrenceCm.proposal
  by_cases early : k s≤5
  · rw [ite_eq_left early,ite_eq_left early]
    unfold stockInterior FifthWindowCase.interior
    rw [←ceil_cast]
    push_cast
    rfl
  · rw [ite_eq_right early,ite_eq_right early]
    by_cases here : v s ≤ stop (q s).N
    · simp [here]
    · rw [ite_eq_right here,ite_eq_right here]
      have high := BitPrivateNumberSchedule.high_iff (q s).live (v s)
      have same : MainInternalRationalOddsScale.high (q s).N (v s) ↔
          NativeLateMainSchedule.threshold (q s).N < v s := Iff.rfl
      by_cases fast : v s≤NativeLateMainSchedule.threshold (q s).N
      · have no : BitPrivateNumberSchedule.high (q s).N (v s) ≠ true :=
          fun h => (not_lt_of_ge fast) (same.mp (high.mp h))
        simp [fast,no]
      · have yes := high.mpr (same.mpr (lt_of_not_ge fast))
        simp [fast,yes]

theorem indexFast : Bounded input room (fun s => MainRetimedCutRecurrenceCm.level s.N (B s) s.j) := by
  have top : Num input room (fun s => MainRetimedCutRecurrenceCm.level s.N (B s) 0) :=
    (BitYSeed.top argN).num.eq fun s => mainLevel_eq s.live 0
  refine ⟨?_,capSmall.mono fun s => level_bound s s.j⟩
  refine Num.recursion (e:=input) (w:=room) (f:=Input.j) (b:=fun s => (cap s.N).size)
    (x:=fun s i => MainRetimedCutRecurrenceCm.level s.N (B s) i) argJ jSmall capSmall.bits
    (fun s i _ => Nat.size_le_size (level_bound s i)) top ?_
  intro orig index prev
  let s := fun x : Index Input.j => x.1
  have current : Bounded _ (fun x => room (s x)) (fun x => MainRetimedCutRecurrenceCm.level (s x).N (B (s x)) x.2.val) :=
    ⟨prev,(capSmall.pull s).mono (fun x => level_bound (s x) x.2.val)⟩
  exact (nextFast s orig (fun x => x.2.val) _ index current (fun _ => rfl)).eq fun x => next_eq (s x) x.2.val

end MainLevelTapeNumbersCm

#print axioms MainLevelTapeNumbersCm.indexFast
