/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainLevelTapeNumbersCm
public import MainRetimedMarkedReserveCm
public import Batteries.Tactic.OpenPrivate
import all MainLevelTapeNumbersCm
import all BitAuxiliaryNumberSchedule
import all BitSeedSelection

@[expose] public section

/-! Compute the widened continuation reserve from the original binary
input and cofinal rate, with the existing bounded arithmetic and prefix. -/
noncomputable section
namespace MainMarkedLevelTapeNumbersCm

open BitXCode BitYFeasible
open BitYSeed (Bounded)
open FifthWindowCase (timeBits baseBits topBits)
open MainLevelTapeNumbersCm (Input input room B cap stockStep stockInterior)
open MainRetimedMarkedReserveCm (level step proposal reserve theta)
open MainRetimedCutRecurrenceCm (base stop)
open private floor_bound stop_bound stock_bound next_bound timeFast floorFast stopFast stockFast
  thresholdFast proposal_fast argN argJ capSmall jSmall from MainLevelTapeNumbersCm
open private ceil_cast from BitAuxiliaryNumberSchedule
open private mainLevel_eq from BitSeedSelection

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6200000

def next (s : Input) (i prev : ℕ) :=
  if i≤5 then stockStep s.N prev else step s.N (B s) prev (BitPrivateNumberSchedule.high s.N prev)

theorem next_eq (s : Input) (i : ℕ) : next s i (level s.N (B s) i) = level s.N (B s) (i+1) := by
  unfold next level
  by_cases small : i≤5
  · rw [ite_eq_left small,ite_eq_left (by omega : i≤6),ite_eq_left (by omega : i+1≤6)]
    rfl
  · rw [ite_eq_right small]
    by_cases edge : i=6
    · subst i
      rw [ite_eq_left (by decide : (6:ℕ)≤6),ite_eq_right (by decide : ¬(6:ℕ)+1≤6)]
      rfl
    · have beyond : ¬i≤6 := by omega
      rw [ite_eq_right beyond,ite_eq_right (by omega : ¬i+1≤6),show i+1-6=(i-6)+1 by omega,
        Function.iterate_succ_apply']

private theorem bounded_next (s : Input) (i prev : ℕ) (small : prev≤cap s.N) : next s i prev ≤ cap s.N := by
  by_cases high : i≤5
  · rw [next,ite_eq_left high]
    simpa only [MainLevelTapeNumbersCm.next,ite_eq_left high] using next_bound s i prev small
  · rw [next,ite_eq_right high,step]
    have floor := floor_bound s
    have stopFit := stop_bound s.N
    have bound : 2*timeBits s.N+1≤cap s.N := by unfold cap; omega
    split
    · exact floor.trans bound
    · apply max_le (stopFit.trans bound)
      have cap' : (100:ℚ)*(timeBits s.N+1)≤cap s.N := by
        unfold cap; push_cast; linarith only [Nat.cast_nonneg (α:=ℚ) s.N.size]
      have prev' : (prev:ℚ)≤cap s.N := by exact_mod_cast small
      have floor' : (base s.N (B s):ℚ)≤2*(timeBits s.N:ℚ)+1 := by exact_mod_cast floor
      unfold proposal theta
      split <;> apply Nat.ceil_le.mpr <;> norm_num [reserve] <;>
        linarith only [cap',prev',floor',Nat.cast_nonneg (α:=ℚ) (timeBits s.N)]

theorem level_bound (s : Input) (i : ℕ) : level s.N (B s) i ≤ cap s.N := by
  induction i with
  | zero =>
    change topBits s.N≤cap s.N
    exact (Nat.le_of_succ_le (LateInternalCutoffCost.topPlus s.live)).trans (Nat.le_add_right _ _)
  | succ i ih => rw [←next_eq]; exact bounded_next s i _ ih

private theorem nextFast {S : Type} {e : S→T} {w : S→ℕ} (q : S→Input)
    (source : Fast e w (fun s => input (q s))) (k v : S→ℕ)
    (index : Num e w k) (prior : Bounded e w v) (scale : ∀ s, w s=room (q s)) :
    Num e w (fun s => next (q s) (k s) (v s)) := by
  obtain rfl := funext scale
  have t : Bounded e (fun u => room (q u)) (fun s => timeBits (q s).N) :=
    ⟨timeFast.num.bind q source,timeFast.small.pull q⟩
  have b : Bounded e (fun u => room (q u)) (fun s => base (q s).N (B (q s))) :=
    ⟨floorFast.num.bind q source,floorFast.small.pull q⟩
  have g : Bounded e (fun u => room (q u)) (fun s => stop (q s).N) :=
    ⟨stopFast.num.bind q source,stopFast.small.pull q⟩
  have c : Bounded e (fun u => room (q u)) (fun s => baseBits (q s).N) :=
    ⟨stockFast.num.bind q source,stockFast.small.pull q⟩
  have threshold := thresholdFast.bind q source
  have old := c.max (proposal_fast t prior c stockInterior (61/50) (by norm_num [stockInterior]) (by norm_num))
  have fast := g.max (proposal_fast t prior b reserve (61/50) (by norm_num [reserve]) (by norm_num))
  have ordinary := g.max (proposal_fast t prior b reserve (69/20) (by norm_num [reserve]) (by norm_num))
  apply (index.branch (.const 5) old.num (prior.num.branch g.num b.num
    (prior.num.branch threshold ordinary.num fast.num))).eq
  intro s
  unfold next stockStep FifthHighBoxes.nextBits ShortDescent.proposed step proposal theta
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

theorem indexFast : Bounded input room (fun s => level s.N (B s) s.j) := by
  have top : Num input room (fun s => level s.N (B s) 0) :=
    (BitYSeed.top argN).num.eq fun s => mainLevel_eq s.live 0
  refine ⟨?_,capSmall.mono fun s => level_bound s s.j⟩
  refine Num.recursion (e:=input) (w:=room) (f:=Input.j) (b:=fun s => (cap s.N).size)
    (x:=fun s i => level s.N (B s) i) argJ jSmall capSmall.bits
    (fun s i _ => Nat.size_le_size (level_bound s i)) top ?_
  intro orig index prev
  let s := fun x : Index Input.j => x.1
  have current : Bounded _ (fun x => room (s x)) (fun x => level (s x).N (B (s x)) x.2.val) :=
    ⟨prev,(capSmall.pull s).mono (fun x => level_bound (s x) x.2.val)⟩
  exact (nextFast s orig (fun x => x.2.val) _ index current (fun _ => rfl)).eq fun x => next_eq (s x) x.2.val

end MainMarkedLevelTapeNumbersCm

#print axioms MainMarkedLevelTapeNumbersCm.indexFast
