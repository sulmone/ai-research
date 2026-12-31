/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorScreen
public import ReachedFloorCounterDraft
import all ReachedFloorCounterDraft

@[expose] public section

noncomputable section
namespace Wave3GMainFloorFrame

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls charge)
open FairStoppedSuffix Reader
open TenScreenSchedule
open scoped Classical Topology

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def quota (B : ℚ) (N : ℕ) : ℕ := LatePrivateCutoffs.units (B-1/100000) N

theorem quota_price {B : ℚ} (blo : A_10≤(B:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      exp (((B:ℝ)-1/20000)*H N)≤(quota B N:ℝ) ∧
      (quota B N:ℝ)≤exp (((B:ℝ)-1/200000)*H N) := by
  have qpos : (0:ℝ)<((B-1/100000:ℚ):ℝ) := by
    push_cast
    norm_num [A_10] at blo
    linarith only [blo]
  have rate : Tendsto (fun N=>log (quota B N:ℝ)/H N) atTop (𝓝 ((B:ℝ)-1/100000)) := by
    simpa only [quota,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (LatePrivateCutoffs.units_limit qpos)
  have below := rate.eventually (lt_mem_nhds (show (B:ℝ)-1/20000<(B:ℝ)-1/100000 by linarith))
  have above := rate.eventually (gt_mem_nhds (show (B:ℝ)-1/100000<(B:ℝ)-1/200000 by linarith))
  filter_upwards [below,above,timeTop.eventually_gt_atTop 0] with N lo hi Hp
  have q0 : (0:ℝ)<quota B N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [←exp_log q0]
  exact ⟨exp_le_exp.mpr ((lt_div_iff₀ Hp).mp lo).le,
    exp_le_exp.mpr ((div_lt_iff₀ Hp).mp hi).le⟩

def failure {N : ℕ} (r : Calls×Outcome N Word) : ℝ :=
  if r.2.failedFlag then 1 else 0

private theorem oneStep (N : ℕ) (z : Result N Unit) :
    (charge z).algebraic≤1 ∧ (charge z).candidates≤1 := by
  simp only [charge]
  constructor <;> (generalize Bool.or _ _=flag; cases flag <;> decide)

/-- The exact capped reader has the same exhaustion probability as
independent repetitions when each report counter covers the raw cap. -/
theorem exhaustion {N : ℕ} (once : Reader (Result N Unit)) :
    ∀ k a c : ℕ,k≤a → k≤c →
    (ReachedFloorCounterDraft.drive once k a c).mean failure =
      (1-once.mean Wave3GTerminalScreen.score)^k := by
  intro k
  induction k with
  | zero =>
    intro a c _ _
    simp [ReachedFloorCounterDraft.drive,failure,Reader.mean,Outcome.failedFlag]
  | succ k ind =>
    intro a c ka kc
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
    let t := (1-once.mean Wave3GTerminalScreen.score)^k
    rw [ReachedFloorCounterDraft.drive,Reader.mean_bind]
    have onward (z : Result N Unit) :
        (if z.outcome.failedFlag then
          (ReachedFloorCounterDraft.drive once k (a+1-(charge z).algebraic)
            (c+1-(charge z).candidates)).bind (fun r => .done ((charge z).add r.1,r.2))
          else .done (charge z,z.outcome)).mean failure =
        (1-Wave3GTerminalScreen.score z)*t := by
      obtain ⟨ha,hc⟩ := oneStep N z
      by_cases lost : z.outcome.failedFlag=true
      · simp only [ite_eq_left lost,Reader.mean_bind,Reader.mean,Wave3GTerminalScreen.score,sub_zero,one_mul]
        change (ReachedFloorCounterDraft.drive once k (a+1-(charge z).algebraic)
          (c+1-(charge z).candidates)).mean failure=t
        exact ind _ _ (by omega) (by omega)
      · simp [Reader.mean,failure,lost,Wave3GTerminalScreen.score]
    simp_rw [onward,Reader.mean_mul,pow_succ]
    have complement : once.mean (fun z=>1-Wave3GTerminalScreen.score z)=
        1-once.mean Wave3GTerminalScreen.score := by
      have neg : once.mean (fun z=>-Wave3GTerminalScreen.score z) =
          -once.mean Wave3GTerminalScreen.score := by
        calc
          _ = once.mean (fun z=>Wave3GTerminalScreen.score z*(-1)) := by
            simp only [mul_neg_one]
          _ = _ := by rw [Reader.mean_mul,mul_neg_one]
      simp only [sub_eq_add_neg,Reader.mean_add,Reader.mean_const,neg]
    rw [complement,mul_comm t]

/-- The report success constant fits the final active counter. -/
theorem retry_bound {B : ℚ} (blo : A_10≤(B:ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ (p : ℝ),p≤1 →
    (1/48)*exp (-((Wave3GMainWidenedRoom.loss (B:ℝ) 1000+2/1000)*H N))≤p →
    (1-p)^(quota B N)≤exp (-(exp ((1/20000)*H N)/48)) := by
  let e : ℝ := 1/20000
  have ep : 0<e := by norm_num [e]
  have room := Wave3GMainResidentRank.retry_room blo
  filter_upwards [quota_price blo,timeTop.eventually_gt_atTop 0] with N haveQuota Hp
  intro p p1 pf
  have g : exp (e*H N)/48≤(quota B N:ℝ)*p := by
    have pays : exp (e*H N)≤exp (((B:ℝ)-e)*H N)*
        exp (-((Wave3GMainWidenedRoom.loss (B:ℝ) 1000+2/1000)*H N)) := by
      rw [←exp_add,exp_le_exp]
      have cost := mul_le_mul_of_nonneg_right room Hp.le
      dsimp only [e]
      linarith only [cost]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right pays (by norm_num : (0:ℝ)≤48)
      _ = exp (((B:ℝ)-e)*H N)*((1/48)*exp
          (-((Wave3GMainWidenedRoom.loss (B:ℝ) 1000+2/1000)*H N))) := by ring
      _ ≤ _ := mul_le_mul haveQuota.1 pf (by positivity) (Nat.cast_nonneg _)
  have each : 1-p≤exp (-p) := by linarith only [add_one_le_exp (-p)]
  calc
    _ ≤ (exp (-p))^(quota B N) := pow_le_pow_left₀ (sub_nonneg.mpr p1) each _
    _ ≤ _ := by
      rw [←exp_nat_mul,exp_le_exp]
      dsimp only [e] at g
      linarith only [g]

theorem retry_price {B : ℚ} (blo : A_10≤(B:ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ (p : ℝ),p≤1 →
    (1/48)*exp (-((Wave3GMainWidenedRoom.loss (B:ℝ) 1000+2/1000)*H N))≤p →
    (1-p)^(quota B N)≤exp (-(K*H N)) := by
  let e : ℝ := 1/20000
  have ep : 0<e := by norm_num [e]
  filter_upwards [retry_bound blo,timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (96*K/e^2)] with N retry Hp Hk
  intro p p1 pf
  have growth : K*H N≤exp (e*H N)/48 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<48)).mpr
    have k := (div_le_iff₀ (sq_pos_of_pos ep)).mp Hk
    have paid := mul_le_mul_of_nonneg_right k Hp.le
    have quad := quadratic_le_exp_of_nonneg (mul_nonneg ep.le Hp.le)
    have first : K*H N*48≤(e*H N)^2/2 := by
      rw [show K*H N*48=(96*K*H N)/2 by ring]
      exact div_le_div_of_nonneg_right (paid.trans_eq (by ring)) (by norm_num)
    exact first.trans ((le_add_of_nonneg_left (add_nonneg zero_le_one
      (mul_nonneg ep.le Hp.le))).trans quad)
  exact (retry p p1 pf).trans (exp_le_exp.mpr (neg_le_neg growth))

end Wave3GMainFloorFrame

#print axioms Wave3GMainFloorFrame.quota_price
#print axioms Wave3GMainFloorFrame.exhaustion
#print axioms Wave3GMainFloorFrame.retry_bound
#print axioms Wave3GMainFloorFrame.retry_price
