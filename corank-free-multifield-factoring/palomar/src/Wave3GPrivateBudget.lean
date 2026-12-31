/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateSurplus
import all FastEllipticSchedule

@[expose] public section

noncomputable section
namespace Wave3GPrivateBudget

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open FifthHighBoxes (E)
open GuardedCantorRecognition (cutoffBits)
open LateAuxiliarySchedule (base reserve)
open scoped Topology
open private ceilDivMul from FastEllipticSchedule

private theorem elliptic_log_lower (y : ℕ) :
    (1414/1000:ℝ)*E (cutoffBits y) ≤ log (LateInternalGatePrices.elliptic y:ℝ) := by
  let a := cutoffBits y
  have p1 : (7071:ℝ)*(a:ℝ)≤(SmallPart.ceilDiv (7071*a) 10000:ℝ)*10000 := by
    exact_mod_cast (ceilDivMul (a:=7071*a) (by decide : 0<10000))
  have p2 : (500021213:ℝ)*(a:ℝ)≤
      (SmallPart.ceilDiv (500021213*a) 707100000:ℝ)*707100000 := by
    exact_mod_cast (ceilDivMul (a:=500021213*a) (by decide : 0<707100000))
  have lower : (1414/1000:ℝ)*(a:ℝ)≤
      (SmallPart.ceilDiv (7071*a) 10000:ℝ)+(SmallPart.ceilDiv (500021213*a) 707100000:ℝ) := by
    linarith only [p1,p2,(Nat.cast_nonneg a : (0:ℝ)≤a)]
  have paid := mul_le_mul_of_nonneg_right lower (log_nonneg (by norm_num : (1:ℝ)≤2))
  unfold LateInternalGatePrices.elliptic E
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,log_pow]
  simp only [add_mul] at paid ⊢
  simpa only [a,mul_assoc] using paid

/-- Even the last elliptic gate alone, multiplied by the stock fifth
screen's visit ceiling, already exceeds the near-optimal batch exponent.
This is a statement about the charged reserve, not the realized visits. -/
theorem fifth_reserve {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop, ∀ cols : ℕ,
      exp ((1908/1000:ℝ)*H N)≤
        ((LatePrivateCutoffs.caps k N cols).visits (4:Fin 5):ℝ) *
          (LateInternalGatePrices.elliptic (BitScreenPrice.target N (4:Fin 5)):ℝ) := by
  let i : Fin 5 := 4
  let j : Fin 6 := 4
  have a : (14/25:ℝ)<BitScreenPrice.fraction i*sqrt (500/1077:ℝ) := by
    have low : (84/125:ℝ)<sqrt (500/1077:ℝ) :=
      (lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [show BitScreenPrice.fraction i = (5/6:ℝ) by norm_num [BitScreenPrice.fraction,i]]
    linarith only [low]
  have d : (1117/1000:ℝ)<base k+reserve k/2+(5-(j.val:ℝ))*(1077/6875) := by
    have stock := (NativeLateMainSchedule.tightBase late).1
    change (96149971/100000000:ℝ)≤base k at stock
    have res := (LatePrivateCutoffs.zetaPos k).le
    norm_num [j]
    linarith only [stock,res]
  filter_upwards [(BitScreenPrice.cutoff_rate i).eventually (lt_mem_nhds a),
    (LatePrivateCutoffs.counter_limit late j).eventually (lt_mem_nhds d),
    timeTop.eventually_gt_atTop 0] with N ell count Hp
  intro cols
  have stock : (1117/1000:ℝ)*H N≤log ((LatePrivateCutoffs.caps k N cols).visits i : ℝ) := by
    have step := ((lt_div_iff₀ Hp).mp count).le
    change _≤log (LatePrivateCutoffs.counter k N j:ℝ)
    exact step
  have root : (14/25:ℝ)*H N≤E (cutoffBits (BitScreenPrice.target N i)) :=
    ((lt_div_iff₀ Hp).mp ell).le
  have gate := (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ)≤1414/1000)).trans
    (elliptic_log_lower (BitScreenPrice.target N i))
  have visitPos : (0:ℝ)<(LatePrivateCutoffs.caps k N cols).visits i := by
    exact Nat.cast_pos.mpr (LatePrivateCutoffs.counter_pos k N j)
  have ellPos : (0:ℝ)<LateInternalGatePrices.elliptic (BitScreenPrice.target N i) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  apply (log_le_log_iff (exp_pos _) (mul_pos visitPos ellPos)).mp
  rw [log_exp,log_mul visitPos.ne' ellPos.ne']
  linarith only [stock,gate,Hp.le]

theorem exceeds_coppersmith : Coppersmith.C_m+(1/200:ℝ)<1908/1000 := by
  linarith only [Coppersmith.C_m_bounds.2]

end Wave3GPrivateBudget

#print axioms Wave3GPrivateBudget.fifth_reserve
#print axioms Wave3GPrivateBudget.exceeds_coppersmith
