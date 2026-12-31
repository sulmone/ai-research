/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridMarkedDebitCm
public import MainHybridLevelGapCm

@[expose] public section

/-! Pay the padded strip rank of a marked frame from the literal
retimed width, its rational carrier, and the clean cofactor count. -/
noncomputable section
namespace MainHybridMarkedRankPriceCm

open Real Finset
open BitYSource.Rank (Request)
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open MainHybridTrialLawCm (domain)
open MainHybridMarkedGateCm (rationalPoints ordinaryPoints)
open FifthOwnRawSearch (rankSpace)
open MainHybridFrameDebitCm (Prices)

set_option autoImplicit false
set_option maxRecDepth 26500
set_option maxHeartbeats 4300000

variable {N k : ℕ}

theorem width_volume (c : Plan N) (a : Setting k N) (q : ℕ) (s : ZMod q) (h j : ℕ)
    (positive : 0<q) (upper : q≤2^(c.level j).bits) :
    (1 : ℝ) ≤ ((c.later a q s h j).s.V : ℝ)^2/q := by
  have leq : q ≤ (c.later a q s h j).s.V^2 := by
    let e := (c.cut j).bits
    let b := Wave3GPrivateTenMainInputs.base N c.floor
    have margin := FifthWindowCase.widthMargin e b
    have exponent : e ≤ 2*FifthWindowCase.boxBits e b := by omega
    change q≤(2^FifthWindowCase.boxBits e b)^2
    rw [←pow_mul,Nat.mul_comm _ 2]
    exact upper.trans (Nat.pow_le_pow_right (by decide) exponent)
  exact (one_le_div (Nat.cast_pos.mpr positive)).mpr (by exact_mod_cast leq)

theorem prices (r : Request N) (s : ZMod r.s.q) (prime : r.s.q.Prime)
    {K : Finset FieldIncidences.Point} {invAlg invRaw : ℕ} {μ rd ad : ℝ}
    (volume : 1≤(r.s.V:ℝ)^2/r.s.q) (algPos : 0<ad) (ratPos : 0<rd)
    (paidAlg : 1≤(invAlg:ℝ)*ad) (paidRaw : 8≤(invRaw:ℝ)*rd*ad)
    (clean : μ/4≤(K.card:ℝ)) (ordinary : ((ordinaryPoints r s).card:ℝ)≤3*μ/2)
    (carrier : ((r.s.V:ℝ)^2/r.s.q)*rd/2≤((rationalPoints r s).card:ℝ))
    (mean : ((rationalPoints r s).card:ℝ)*ad≤μ) :
    Prices invAlg invRaw (domain r s) (rationalPoints r s) (ordinaryPoints r s) K := by
  let V := (r.s.V:ℝ)^2/r.s.q
  let P := rationalPoints r s
  have v0 : 0≤V := zero_le_one.trans volume
  have Ppos : 0<(P.card:ℝ) := (div_pos (mul_pos (zero_lt_one.trans_le volume) ratPos) (by norm_num)).trans_le carrier
  have rank : (rankSpace (domain r s).card:ℝ)≤6*V :=
    MainInternalSearchRanks.rank prime s (card_pos.mp (Nat.cast_pos.mp Ppos)) volume
  have A0 : 0≤(invAlg:ℝ) := Nat.cast_nonneg _
  have R0 : 0≤(invRaw:ℝ) := Nat.cast_nonneg _
  have K0 : 0≤(K.card:ℝ) := Nat.cast_nonneg _
  have payA := mul_le_mul_of_nonneg_right paidAlg Ppos.le
  have mulmean := mul_le_mul_of_nonneg_left mean A0
  have pc := mul_le_mul_of_nonneg_left clean A0
  have ratio : (P.card:ℝ)≤4*(invAlg:ℝ)*K.card := by nlinarith only [payA,mulmean,pc]
  have cap : ((ordinaryPoints r s).card:ℝ)≤16*K.card := by linarith only [ordinary,clean,K0]
  have payR := mul_le_mul_of_nonneg_right paidRaw v0
  have pop := mul_le_mul_of_nonneg_right carrier (mul_nonneg R0 algPos.le)
  have m := mul_le_mul_of_nonneg_left mean R0
  have rc := mul_le_mul_of_nonneg_left clean R0
  have raw : (rankSpace (domain r s).card:ℝ)≤256*(invRaw:ℝ)*K.card := by
    nlinarith only [payR,pop,m,rc,rank,v0]
  exact ⟨by exact_mod_cast raw,by exact_mod_cast ratio,by exact_mod_cast cap⟩

end MainHybridMarkedRankPriceCm

#print axioms MainHybridMarkedRankPriceCm.prices
