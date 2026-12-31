/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalCapCm
public import GroupedAuxCensoredMissCm
public import NarrowCarrierRankWalkCm

@[expose] public section

/-! Explicit rational caps for the tagged source and ordinary bulk census.
Both counts refer to the same original address law and rational smooth cutoff. -/
noncomputable section
namespace NarrowScheduledCapsCm

open Real Filter IntegerInputScales AuxiliaryPrintedScales FifthIncoming
open FifthOwnRationalPopulation (timeTop)
open NarrowRationalAverageCm (carrier)
open NarrowRationalCapCm (numerators)
open Coppersmith CoppersmithUnaryPeeling
open BitYBackend
open scoped Topology

set_option maxRecDepth 28000
set_option maxHeartbeats 4500000

abbrev κ := kappa_u

def sourceCap (N : ℕ) : ℕ := LatePrivateCutoffs.units (3/4) N
def bulkCap (N : ℕ) : ℕ := LatePrivateCutoffs.units (17/10) N

def sourceCount (B lo hi : ℝ) (N p : ℕ) (a : ℕ × ℕ) : ℕ :=
  (carrier (numerators (alphabet κ lo N) (height κ N) (alphabet κ ((hi+B)/2) N) p)
    p a.1 a.2 (alphabet κ ((hi+B)/2) N)).card

def bulkCount (B lo : ℝ) (N : ℕ) (a : ℕ × ℕ) : ℕ :=
  (carrier (numerators (alphabet κ lo N) (height κ N) (alphabet κ B N) 1)
    1 a.1 a.2 (alphabet κ B N)).card

theorem sourceCap_pos (N : ℕ) : 0 < sourceCap N := Nat.pow_pos (by decide)
theorem bulkCap_pos (N : ℕ) : 0 < bulkCap N := Nat.pow_pos (by decide)

private theorem exponential_bounds {f : ℕ → ℕ} {a δ : ℝ} (dp : 0 < δ)
    (fp : ∀ N, 0 < f N) (sc : Tendsto (fun N => log (f N:ℝ)/H N) atTop (𝓝 a)) :
    ∀ᶠ N : ℕ in atTop,
      exp ((a-δ)*H N) ≤ (f N:ℝ) ∧ (f N:ℝ) ≤ exp ((a+δ)*H N) := by
  filter_upwards [sc.eventually (Ioo_mem_nhds (sub_lt_self _ dp) (lt_add_of_pos_right _ dp)),
    timeTop.eventually_gt_atTop 0] with N paid h0
  have pos : 0 < (f N:ℝ) := Nat.cast_pos.mpr (fp N)
  constructor
  · rw [← exp_log pos, exp_le_exp]
    exact ((lt_div_iff₀ h0).mp paid.1).le
  · rw [← exp_log pos, exp_le_exp]
    exact ((div_lt_iff₀ h0).mp paid.2).le

private theorem alphabet_bounds {e δ : ℝ} (ep : 0 < e) (dp : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, exp ((e-δ)*H N) ≤ (alphabet κ e N:ℝ) ∧
      (alphabet κ e N:ℝ) ≤ exp ((e+δ)*H N) :=
  exponential_bounds dp (fun _ => Nat.pow_pos (by decide)) (alphabetScale κ e kappa_u_pos ep)

private theorem estimate {V p N : ℕ} {e l d : ℝ}
    (vh : (V:ℝ) ≤ exp (e*H N)) (pl : exp (l*H N) ≤ (p:ℝ)) :
    (V:ℝ)^2/p*exp (-(d*H N)) ≤ exp ((2*e-l-d)*H N) := by
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg V) vh 2
  have quotient : (V:ℝ)^2/p ≤ (exp (e*H N))^2/exp (l*H N) := by
    exact (div_le_div_of_nonneg_right sq (Nat.cast_nonneg p)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (exp_pos _) pl)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right quotient (exp_pos _).le
    _ = _ := by
      rw [← exp_nat_mul, ← exp_sub, ← exp_add]
      congr 1
      norm_num
      ring

private theorem charge {N c : ℕ} {m e : ℝ} (hp : 0 < c)
    (size : 250*log 16 ≤ H N) (upper : m ≤ exp ((e-1/250)*H N))
    (lower : exp (e*H N) ≤ (c:ℝ)) :
    m/(c:ℝ) ≤ 1/16 := by
  have paid : log 16 ≤ (1/250:ℝ)*H N := by linarith only [size]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr
  calc
    _ ≤ exp ((e-1/250)*H N) := upper
    _ ≤ exp (-(log 16)+e*H N) := exp_le_exp.mpr (by linarith only [paid])
    _ = (1/16:ℝ)*exp (e*H N) := by rw [exp_add, exp_neg, exp_log (by norm_num : (0:ℝ)<16), one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by norm_num)

theorem debt (rh : RiemannHypothesis) {B lo hi : ℝ}
    (Bp : 0 < B) (Bbound : B ≤ 24/25) (base : B ≤ lo) (ordered : lo ≤ hi)
    (loss : (9/40:ℝ) ≤ 1/κ/(3*lo)) (narrow : hi-lo ≤ 1/100) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (room : 0 < envSize (height κ N)),
      alphabet κ lo N ≤ p → p ≤ alphabet κ hi N →
      let P := PhysicalUnmarkedLaw.rational (height κ N) room
      P.mean (fun a => (sourceCount B lo hi N p a:ℝ))/(sourceCap N:ℝ) +
        P.mean (fun a => (bulkCount B lo N a:ℝ))/(bulkCap N:ℝ) ≤ 1/8 := by
  let ε : ℝ := 1/10000
  let W := (hi+B)/2
  have εp : 0 < ε := by norm_num [ε]
  have lp : 0 < lo := Bp.trans_le base
  have hip : 0 < hi := lp.trans_le ordered
  have Wp : 0 < W := by dsimp only [W]; positivity
  have source := NarrowRationalCapCm.eventual rh κ W κ lo κ hi ε
    kappa_u_pos Wp kappa_u_pos lp kappa_u_pos hip εp
  have bulk := NarrowRationalCapCm.eventual rh κ B κ lo κ hi ε
    kappa_u_pos Bp kappa_u_pos lp kappa_u_pos hip εp
  have sCap := exponential_bounds εp sourceCap_pos
    (LatePrivateCutoffs.units_limit (c:=3/4) (by norm_num))
  have bCap := exponential_bounds εp bulkCap_pos
    (LatePrivateCutoffs.units_limit (c:=17/10) (by norm_num))
  filter_upwards [source, bulk, alphabet_bounds Wp εp, alphabet_bounds Bp εp,
    alphabet_bounds lp εp, sCap, bCap, timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (250*log 16)] with N s b Wlim Blim Llim slim blim h0 hlarge
  intro p room lower upper P
  have pp : 0 < p := (show 0 < alphabet κ lo N from Nat.pow_pos (by decide)).trans_le lower
  have sMean := s p pp upper room
  have bMean := b 1 (by decide) (Nat.succ_le_of_lt (Nat.pow_pos (by decide))) room
  have sBound := estimate Wlim.2 (Llim.1.trans (Nat.cast_le.mpr lower))
    (d:=1/κ/(3*lo)-ε)
  have bBound := estimate Blim.2 (show exp ((0:ℝ)*H N) ≤ ((1:ℕ):ℝ) by simp)
    (d:=1/κ/(3*lo)-ε)
  have shi : 2*(W+ε)-(lo-ε)-(1/κ/(3*lo)-ε) ≤ (3/4:ℝ)-ε-1/250 := by
    dsimp only [W,ε]
    linarith only [loss,Bbound,narrow]
  have bhi : 2*(B+ε)-0-(1/κ/(3*lo)-ε) ≤ (17/10:ℝ)-ε-1/250 := by
    dsimp only [ε]
    linarith only [loss,Bbound]
  have sc : P.mean (fun a => (sourceCount B lo hi N p a:ℝ)) ≤
      exp (((3/4:ℝ)-ε-1/250)*H N) := by
    rw [show P.mean (fun a => (sourceCount B lo hi N p a:ℝ)) =
      originalMean (height κ N) (fun Q r => (sourceCount B lo hi N p (Q,r):ℝ)) from
        PhysicalUnmarkedLaw.rationalMean (height κ N) room
          (fun Q r => (sourceCount B lo hi N p (Q,r):ℝ))]
    exact sMean.trans (sBound.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right shi h0.le)))
  have bc : P.mean (fun a => (bulkCount B lo N a:ℝ)) ≤
      exp (((17/10:ℝ)-ε-1/250)*H N) := by
    rw [show P.mean (fun a => (bulkCount B lo N a:ℝ)) =
      originalMean (height κ N) (fun Q r => (bulkCount B lo N (Q,r):ℝ)) from
        PhysicalUnmarkedLaw.rationalMean (height κ N) room
          (fun Q r => (bulkCount B lo N (Q,r):ℝ))]
    exact bMean.trans (bBound.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right bhi h0.le)))
  have sCharge := charge (sourceCap_pos N) hlarge sc (by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using slim.1)
  have bCharge := charge (bulkCap_pos N) hlarge bc (by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using blim.1)
  linarith only [sCharge,bCharge]

theorem band_debt (rh : RiemannHypothesis) {B margin : ℝ} {s : PeelingStepR}
    (close : b_copp < B) (Bcap : B ≤ 24/25) (incoming : B ≤ s.pLo)
    (width : s.pHi-s.pLo ≤ margin/8)
    (valid : PeelingStepValidAt B κ eta_copp margin s) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (room : 0 < envSize (height κ N)),
      alphabet κ s.pLo N ≤ p → p ≤ alphabet κ s.pHi N →
      let P := PhysicalUnmarkedLaw.rational (height κ N) room
      P.mean (fun a => (sourceCount B s.pLo s.pHi N p a:ℝ))/(sourceCap N:ℝ) +
        P.mean (fun a => (bulkCount B s.pLo N a:ℝ))/(bulkCap N:ℝ) ≤ 1/8 := by
  obtain ⟨pl,ph,_,al,ah,kp,_,work,_,_,_,_⟩ := valid
  have high : eta_copp ≤ 13/100 := by
    linarith only [eta_add_a,a_copp_bounds.1,b_copp_bounds.2]
  have low : (1/8:ℝ) ≤ eta_copp := by
    linarith only [eta_add_a,a_copp_bounds.2,b_copp_bounds.1]
  have narrow : s.pHi-s.pLo ≤ 1/100 := by linarith only [al,ah,high,width]
  have loss : (9/40:ℝ) ≤ 1/κ/(3*s.pLo) := by
    have eq : (1:ℝ)/κ/(3*s.pLo)=1/(3*κ*s.pLo) := by
      field_simp [kp.ne',pl.ne']
    rw [eq]
    linarith only [work,low]
  exact debt rh (b_copp_pos.trans close) Bcap incoming ph.le loss narrow

private theorem units_rate {X : ℕ → Type} {a : ℚ} (ap : 0 < (a:ℝ)) :
    Rate (X:=X) (a:ℝ) (fun N _ => LatePrivateCutoffs.units a N) := by
  refine ⟨ap.le, fun δ dp => ?_⟩
  have h := exponential_bounds dp (fun N => by unfold LatePrivateCutoffs.units; positivity)
    (LatePrivateCutoffs.units_limit ap)
  exact h.mono (fun _ hs _ => hs.2)

theorem source_rate {X : ℕ → Type} : Rate (X:=X) (3/4) (fun N _ => sourceCap N) := by
  simpa only [sourceCap,Rat.cast_div,Rat.cast_ofNat] using
    (units_rate (X:=X) (a:=3/4) (by norm_num))

theorem bulk_rate {X : ℕ → Type} : Rate (X:=X) (17/10) (fun N _ => bulkCap N) := by
  simpa only [bulkCap,Rat.cast_div,Rat.cast_ofNat] using
    (units_rate (X:=X) (a:=17/10) (by norm_num))

/-- Across the request list and all address groups, the retained algebraic
work keeps at least seven hundredths of an exponent below 2B. -/
theorem retained_work {X : ℕ → Type} {B : ℝ} {η : ℚ}
    (close : b_copp < B) (ηp : 0 < (η:ℝ)) (pool : (η:ℝ) ≤ eta_copp)
    {requests fee : Cost X} (req : Rate B requests) (screen : Rate 0 fee) :
    Rate (2*B-7/100) (fun N x => (8*N.size) *
      (requests N x * (LatePrivateCutoffs.units η N * (sourceCap N * fee N x)))) := by
  have groups : Rate (X:=X) 0 (fun N _ => 8*N.size) := (Rate.c 8).left Rate.bits
  have cost := groups.left (req.mul ((units_rate (X:=X) ηp).mul (source_rate.right screen)))
  apply cost.widen
  have ηcap : eta_copp ≤ 13/100 := by
    linarith only [eta_add_a,a_copp_bounds.1,b_copp_bounds.2]
  linarith only [close,b_copp_bounds.1,ηcap,pool]

/-- The bulk archive is shared across requests. The same exponent margin
allows one bulk sweep per coefficient slot at each address group. -/
theorem retained_bulk_work {X : ℕ → Type} {B : ℝ} {η : ℚ}
    (close : b_copp < B) (ηp : 0 < (η:ℝ)) (pool : (η:ℝ) ≤ eta_copp)
    {fee : Cost X} (screen : Rate 0 fee) :
    Rate (2*B-7/100) (fun N x => (8*N.size) *
      (LatePrivateCutoffs.units η N * (bulkCap N * fee N x))) := by
  have groups : Rate (X:=X) 0 (fun N _ => 8*N.size) := (Rate.c 8).left Rate.bits
  have cost := groups.left ((units_rate (X:=X) ηp).mul (bulk_rate.right screen))
  apply cost.widen
  have ηcap : eta_copp ≤ 13/100 := by
    linarith only [eta_add_a,a_copp_bounds.1,b_copp_bounds.2]
  linarith only [close,b_copp_bounds.1,ηcap,pool]

end NarrowScheduledCapsCm

#print axioms NarrowScheduledCapsCm.debt
#print axioms NarrowScheduledCapsCm.band_debt
#print axioms NarrowScheduledCapsCm.source_rate
#print axioms NarrowScheduledCapsCm.bulk_rate
#print axioms NarrowScheduledCapsCm.retained_work
#print axioms NarrowScheduledCapsCm.retained_bulk_work
