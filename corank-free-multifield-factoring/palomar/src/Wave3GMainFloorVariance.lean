/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorSquare
public import Wave3GMainFloorCloseCells

@[expose] public section

noncomputable section
namespace Wave3GMainFloorVariance

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation
open MainFibreResidualSquare (powerPrice residualPrice)
open scoped Classical Topology

set_option maxRecDepth 17000
set_option maxHeartbeats 5900000

def relativeFactor : ℝ := exp (160*8192+1)

def varianceFactor : ℝ := (5+4*Wave3GMainFloorCloseCells.constant)*relativeFactor^4

/-- The final-frame signed square pays its diagonal with the marked
mean. This retains a relative variance bound when the count mean
is much smaller than its rational carrier. -/
theorem reserve :
    ∀ᶠ N : ℕ in atTop,∀ (S : Finset (ℕ×ℕ)) (m b : ℝ) (d : (ℕ×ℕ)→ℝ),
    0 < m → 0 < b → m/2 ≤ (S.card:ℝ) → exp ((1/1000:ℝ)*H N) ≤ m*b →
    (∀v∈S,b ≤ relativeFactor^2*d v) →
    ((FifthChildSlopeGrid.pairSet (mesh N) S).card:ℝ) ≤ Wave3GMainFloorCloseCells.constant*m^2/sqrt (mesh N:ℝ) →
    let D₀ := ∑v∈S,d v
    0 < D₀ ∧
    1+powerPrice N*b*(S.card:ℝ)+powerPrice N*b^2*((FifthChildSlopeGrid.pairSet (mesh N) S).card:ℝ)+
      residualPrice N*b^2*(S.card:ℝ)^2 ≤ varianceFactor*residualPrice N*D₀^2 := by
  filter_upwards [OriginalWeightedExcess.exponentialReserve 7 600011 (1/1000)
    (by norm_num) (by norm_num) (by norm_num),MainFibreResidualSquare.payments,
    meshRanges,timeTop.eventually_ge_atTop 1000,geometry] with N paidDiag paidNear meshInfo Hbig geo
  intro S m b d mp bp count mulFloor refs close D₀
  let P := powerPrice N
  let η := residualPrice N
  let c := (S.card:ℝ)
  let J := (mesh N:ℝ)
  let C := Wave3GMainFloorCloseCells.constant
  let F := relativeFactor
  have Fp : 0 < F := exp_pos _
  have C0 : 0 ≤ C := by unfold C Wave3GMainFloorCloseCells.constant; norm_num
  have P1 : 1 ≤ P := one_le_rpow geo.1 (by norm_num)
  have P0 : 0 ≤ P := zero_le_one.trans P1
  have η0 : 0 ≤ η := rpow_nonneg (zero_le_one.trans geo.1) _
  have cp : 0 < c := (half_pos mp).trans_le count
  have jp : 0 < J := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le meshInfo.1)
  have half : exp ((1/1000:ℝ)*H N) ≤ 2*(c*b) := by
    have h := mul_le_mul_of_nonneg_right count bp.le
    linarith only [h,mulFloor]
  have lower : 1 ≤ exp (-(1/1000:ℝ)*H N)*(2*(c*b)) := by
    have h := mul_le_mul_of_nonneg_left half (exp_pos (-(1/1000:ℝ)*H N)).le
    rw [←exp_add,show -(1/1000:ℝ)*H N+(1/1000:ℝ)*H N=0 by ring,exp_zero] at h
    exact h
  have dPaid : P*exp (-(1/1000:ℝ)*H N) ≤ η := by
    have q := mul_le_mul_of_nonneg_left paidDiag P0
    unfold P powerPrice at q
    rw [←rpow_add (zero_lt_one.trans_le geo.1)] at q
    have eq : (D N)^(600011+(-(7*IntegerInputScales.B N+600011)))=η := by
      unfold η residualPrice
      congr 1
      ring
    exact q.trans_eq eq
  have diag : P*(c*b) ≤ 2*η*(c*b)^2 := by
    have h := mul_le_mul_of_nonneg_right dPaid
      (show 0≤2*(c*b) from mul_nonneg (by norm_num) (mul_nonneg cp.le bp.le))
    have p : P ≤ 2*η*(c*b) := by
      calc
        _ = P*1 := (mul_one _).symm
        _ ≤ P*(exp (-(1/1000:ℝ)*H N)*(2*(c*b))) := mul_le_mul_of_nonneg_left lower P0
        _ = (P*exp (-(1/1000:ℝ)*H N))*(2*(c*b)) := by ring
        _ ≤ η*(2*(c*b)) := h
        _ = _ := by ring
    have s := mul_le_mul_of_nonneg_right p (mul_nonneg cp.le bp.le)
    exact s.trans_eq (by ring)
  have cb : 1 ≤ c*b := by
    have h : 2 ≤ exp ((1/1000:ℝ)*H N) := by
      linarith only [add_one_le_exp ((1/1000:ℝ)*H N),Hbig]
    linarith only [half,h]
  have one : 1 ≤ 2*η*(c*b)^2 := (one_le_mul_of_one_le_of_one_le P1 cb).trans diag
  have near : P*b^2*((FifthChildSlopeGrid.pairSet (mesh N) S).card:ℝ) ≤ 4*C*η*(c*b)^2 := by
    have n := paidNear.2
    have h : m ≤ 2*c := by linarith only [count]
    have hc := pow_le_pow_left₀ mp.le h 2
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc C0) (sq_nonneg b)
    have s := mul_le_mul_of_nonneg_right n (show 0 ≤ C*m^2*b^2 by positivity)
    have r := mul_le_mul_of_nonneg_left z η0
    have paid := (mul_le_mul_of_nonneg_left close (mul_nonneg P0 (sq_nonneg b)))
    calc
      _ ≤ P*b^2*(C*m^2/sqrt J) := paid
      _ = (P/sqrt J)*(C*m^2*b^2) := by ring
      _ ≤ η*(C*m^2*b^2) := s
      _ ≤ η*(C*(2*c)^2*b^2) := r
      _ = _ := by ring
  have rel (v : ℕ×ℕ) (hv : v∈S) : 0 < d v :=
    pos_of_mul_pos_right (bp.trans_le (refs v hv)) (sq_nonneg F)
  have Dpos : 0 < D₀ := sum_pos rel (card_pos.mp (Nat.cast_pos.mp cp))
  have compare : c*b ≤ F^2*D₀ := by
    have s := sum_le_sum (s:=S) refs
    simpa only [sum_const,nsmul_eq_mul,←mul_sum,F,c,D₀] using s
  have square := pow_le_pow_left₀ (mul_nonneg cp.le bp.le) compare 2
  have bound := mul_le_mul_of_nonneg_left square
    (mul_nonneg (show 0 ≤ 5+4*C by linarith only [C0]) η0)
  refine ⟨Dpos,?_⟩
  calc
    _ ≤ (5+4*C)*η*(c*b)^2 := by nlinarith only [one,diag,near]
    _ ≤ (5+4*C)*η*(F^2*D₀)^2 := bound
    _ = _ := by dsimp only [varianceFactor,F,C]; ring

end Wave3GMainFloorVariance

#print axioms Wave3GMainFloorVariance.reserve
