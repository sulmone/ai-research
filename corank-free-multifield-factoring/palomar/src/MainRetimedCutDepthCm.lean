module

public import MainRetimedPlanRateCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm
import all MainRetimedCutRecurrenceCm

@[expose] public section

/-! The retimed Main itinerary reaches the exact floor within the
resident callback's bounded level stack. -/
noncomputable section
namespace MainRetimedCutDepthCm

open Filter Real IntegerInputScales
open FifthWindowCase (mainDegree timeBits topBits kTop)
open FifthOwnRationalPopulation (scaleTop rootScale)
open MainRetimedCutRecurrenceCm (base stop step level plan floor_eq)
open MainRoutedSchedule (levelBits)
open private time_large high_big stock_geometry from MainRetimedPlanRateCm
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 5200000

def descend (N : ℕ) (B : ℚ) (e : ℕ) := step N B e (BitPrivateNumberSchedule.high N e)

theorem shrink {N : ℕ} {B : ℚ} (b0 : 0≤B) (b1 : B≤24/25) (large : 100≤timeBits N)
    (fast : ∀ e, BitPrivateNumberSchedule.high N e=true → 40*timeBits N≤e) (e : ℕ) :
    descend N B e-stop N ≤ (e-stop N)/2 := by
  by_cases above : stop N < e
  · have h := MainRetimedCutRecurrenceCm.contraction b0 b1 large e _ above (fast e)
    unfold descend
    omega
  · rw [descend,step,ite_eq_left (Nat.le_of_not_gt above)]
    have floor := floor_lt_stop b0 b1 large
    omega

theorem iterated {N : ℕ} {B : ℚ} (b0 : 0≤B) (b1 : B≤24/25) (large : 100≤timeBits N)
    (fast : ∀ e, BitPrivateNumberSchedule.high N e=true → 40*timeBits N≤e) (e j : ℕ) :
    ((descend N B)^[j] e)-stop N ≤ (e-stop N)/2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,←Nat.div_div_eq_div_mul]
    exact (shrink b0 b1 large fast _).trans (Nat.div_le_div_right ih)

private theorem top_small : ∀ᶠ N : ℕ in atTop, topBits N ≤ N.size/128 := by
  have degree := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<83/100))
  filter_upwards [degree,scaleTop.eventually_ge_atTop 1000] with N large root
  have a := (lt_div_iff₀ (show 0<rootScale N by linarith only [root])).mp large
  have d : 100 ≤ mainDegree N := by
    exact_mod_cast (show (100:ℝ)≤ActualFieldDegree.degree (83/100) N by linarith only [a,root])
  have enough : 128 ≤ 2*kTop N := by unfold kTop; omega
  unfold topBits
  refine (Nat.sub_le _ _).trans ?_
  exact (Nat.div_le_div_right (Nat.sub_le _ _)).trans (Nat.div_le_div_left enough (by decide))

theorem terminal {B : ℚ} (b0 : 0≤B) (b1 : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,
      let c := plan N B
      ((c.cut (N.size.size-1)).next) = c.schedule.terminal := by
  filter_upwards [time_large,high_big,stock_geometry,top_small,
    InputDegreeScale.sizeTop.eventually_ge_atTop 128] with N large fast stock size big
  intro c
  have stack : 8≤N.size.size := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show N.size.size≤7 by omega)
    have gt := Nat.lt_size_self N.size
    norm_num at le
    omega
  let j := N.size.size-7
  have eq : 6+(j+1)=N.size.size := by dsimp [j]; omega
  have width : levelBits N 6-stop N ≤ N.size/128 :=
    (Nat.sub_le _ _).trans (((stock.2.2 0 (by decide)).1).trans size)
  have slots : N.size/128 < 2^j := by
    apply (Nat.div_lt_iff_lt_mul (by decide : (0:ℕ)<128)).mpr
    rw [show 2^j*128=2^N.size.size by
      rw [show (128:ℕ)=2^7 by decide,←pow_add,show j+7=N.size.size by dsimp [j]; omega]]
    exact Nat.lt_size_self N.size
  let e := (descend N B)^[j] (levelBits N 6)
  have below : e ≤ stop N := by
    have bound := (iterated b0 b1 large fast (levelBits N 6) j).trans (Nat.div_le_div_right width)
    rw [Nat.div_eq_of_lt slots] at bound
    change e-stop N≤0 at bound
    omega
  change level N B ((N.size.size-1)+1) = Wave3GPrivateTenMainInputs.base N B
  rw [show N.size.size-1+1=N.size.size by omega,←floor_eq,←eq,level,ite_eq_right (by omega),
    show 6+(j+1)-6=j+1 by omega,Function.iterate_succ_apply']
  change descend N B e = base N B
  rw [descend,step,ite_eq_left below]

end MainRetimedCutDepthCm

#print axioms MainRetimedCutDepthCm.terminal
