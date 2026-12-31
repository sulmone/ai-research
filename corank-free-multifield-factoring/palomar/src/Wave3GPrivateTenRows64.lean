/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCenteredVisit

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenRows64

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open Wave3GPrivateTenBoxes Wave3GPrivateTenMask
open Wave3GPrivateTenPhysical
open MainRoutedRational (lowEdge)
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open MainPrivateSharedDraw MainPrivateStoppedClassLaw
open KalaiPhysicalPrivateRow MainPrivateArrayTails MainPrivateOriginalMoments
open MainPrivateJointSign
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 2900000
set_option maxRecDepth 14500
set_option linter.style.haveILetI false

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

private theorem signed_mass {k : ℕ} (hK : cap (u*v) ≤ 2^k) (S : Finset (Reduced (u*v)))
    (I : Classes u v) :
    letI := MainFivePrivateClasses.quadraticDomain (positive (u := u) (v := v))
    letI := finiteClasses (positive (u := u) (v := v))
    singleMass hK (fun T : Classes u v => classEquiv.symm (I*T^2)∈S) =
      formMass hK (rows positive S (classEquiv.symm I)) := by
  letI := MainFivePrivateClasses.quadraticDomain (positive (u := u) (v := v))
  letI := finiteClasses (positive (u := u) (v := v))
  have cond (T : Classes u v) :
      classEquiv.symm (I*T^2)∈S ↔ classEquiv.symm T∈rows positive S (classEquiv.symm I) := by
    rw [rowTest,endpoint_eq,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [←mass_reduced]
  unfold singleMass
  apply sum_congr rfl
  intro T _
  by_cases h : classEquiv.symm (I*T^2)∈S
  · simp only [ite_eq_left h,ite_eq_left ((cond T).mp h)]
  · simp only [ite_eq_right h,ite_eq_right (fun q => h ((cond T).mpr q))]

private theorem upper {k : ℕ} (hK : cap (u*v) ≤ 2^k) (P : Classes u v→Prop) :
    singleMass hK P ≤ 1 := by
  rw [←point_univ hK]
  unfold singleMass
  apply sum_le_sum
  intro c _
  split
  · rfl
  · exact pointWeight_nonneg hK c

def target (N : ℕ) (B : ℚ) : ℕ := 64*LatePrivateCutoffs.units B N

/-- Conditional on a centered mask with at most a quarter of each band
erased, the raw class array contains 64 times the Coppersmith base
quota of represented rows, with exponentially small shortfall mass. -/
theorem raw_rows64 (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {B ζ : ℚ} (bp : (0:ℝ) < B) (zp : (0:ℝ) < ζ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2 < u)] [Fact (2 < v)],u*v=N →
        ∀ {k : ℕ} (hK : cap (u*v) ≤ 2^k) (mask : Mask (u*v)),
        (∀ i, (((sourcePrimes (lowEdge i.2.val)).filter (mask i)).card:ℝ) ≤ 
          ((sourcePrimes (lowEdge i.2.val)).card:ℝ)/4) →
        let S := represented mask
        exp (-((ζ:ℝ)/32*H N)) ≤ singleMass hK (GoodShared S) ∧
        ∀ (I : Classes u v), GoodShared S I →
          physicalEventMass hK
            (fun t : Fin (raw (u*v) B ζ) → Classes u v =>
              MainPrivateQuotaRun.count
                (fun T : Classes u v=>classEquiv.symm (I*T^2)∈S) t < target (u*v) B)
             ≤ 4*exp (-(((B:ℝ)+3*(ζ:ℝ)/16)*H N)) := by
  let ε : ℝ := (ζ:ℝ)/32
  have ep : 0 < ε := by dsimp only [ε]; positivity
  have rpos : (0:ℝ) < rawRate B ζ := by unfold rawRate; push_cast; linarith only [bp,zp]
  have rawLimit := (LatePrivateCutoffs.units_limit rpos).eventually
    (lt_mem_nhds (show (rawRate B ζ:ℝ)-ε < (rawRate B ζ:ℝ) by linarith only [ep]))
  have baseLimit := (LatePrivateCutoffs.units_limit bp).eventually
    (gt_mem_nhds (show (B:ℝ) < (B:ℝ)+ε by linarith only [ep]))
  have rp : 0 < 5*(ζ:ℝ)/32 := by positivity
  filter_upwards [rawLimit,baseLimit,retained_row_mass rh grh ep,timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (log 128/(5*(ζ:ℝ)/32))] with N rawLo baseHi main Hp large
  intro odd rough u v hu hv eq k hK mask sparse S
  subst N
  let n := u*v
  letI := MainFivePrivateClasses.quadraticDomain (positive (u := u) (v := v))
  letI := finiteClasses (positive (u := u) (v := v))
  obtain ⟨gen,rows⟩ := main (positive (u := u) (v := v)) hK mask odd rough sparse
  refine ⟨?_,?_⟩
  · change exp (-((ζ:ℝ)/32*H n)) ≤ singleMass hK (fun c : Classes u v => classEquiv.symm c∈good positive S)
    rw [mass_reduced]
    exact gen
  intro I selected
  let P := fun T : Classes u v=>classEquiv.symm (I*T^2)∈S
  let m := (raw n B ζ:ℝ)*singleMass hK P
  let e := ((B:ℝ)+3*(ζ:ℝ)/16)*H n
  have pLow : exp (-((920/1155+ε)*H n)) ≤ singleMass hK P := by
    dsimp only [P]
    rw [signed_mass]
    exact rows (classEquiv.symm I) selected
  have rawP : (0:ℝ) < raw n B ζ := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rawBound : exp (((rawRate B ζ:ℝ)-ε)*H n) ≤ raw n B ζ :=
    (exp_le_exp.mpr ((lt_div_iff₀ Hp).mp rawLo).le).trans_eq (exp_log rawP)
  have mean : exp e ≤ m := by
    have x := mul_le_mul rawBound pLow (exp_pos _).le rawP.le
    rw [←exp_add] at x
    have eq : ((rawRate B ζ:ℝ)-ε)*H n + -((920/1155+ε)*H n)=e := by
      unfold rawRate e ε
      push_cast
      ring
    rw [eq] at x
    exact x
  have baseP : (0:ℝ) < LatePrivateCutoffs.units B n := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have baseBound : (LatePrivateCutoffs.units B n:ℝ) ≤ exp (((B:ℝ)+ε)*H n) :=
    (log_le_iff_le_exp baseP).mp ((div_lt_iff₀ Hp).mp baseHi).le
  have gap : (128:ℝ) ≤ exp ((5*(ζ:ℝ)/32)*H n) :=
    (log_le_iff_le_exp (by norm_num)).mp (by
      rw [mul_comm]
      exact (div_le_iff₀ rp).mp large)
  have room : (2:ℝ)*(target n B:ℝ) ≤ m := by
    have t := mul_le_mul gap baseBound baseP.le (exp_pos _).le
    rw [←exp_add] at t
    have x : (5*(ζ:ℝ)/32)*H n+((B:ℝ)+ε)*H n=e := by unfold e ε; ring
    rw [x] at t
    have eq : (2:ℝ)*(target n B:ℝ)=128*(LatePrivateCutoffs.units B n:ℝ) := by
      unfold target
      push_cast
      ring
    rw [eq]
    exact t.trans mean
  have mp : 0 < m := (exp_pos _).trans_le mean
  have lt : (target n B:ℝ) < m := by linarith only [room,mp]
  have q := too_few hK P (target n B) lt
  have nonneg : 0 ≤ m-(target n B:ℝ) := (sub_pos.mpr lt).le
  have halves : (m/2)^2 ≤ (m-(target n B:ℝ))^2 := by gcongr; linarith only [room]
  have numer : m*(1-singleMass hK P) ≤ m := by
    have pos := (exp_pos _).trans_le pLow
    exact mul_le_mul_of_nonneg_left (by linarith only [pos]) mp.le |>.trans_eq (mul_one m)
  apply q.trans
  calc
    _  ≤  m/(m/2)^2 := by
      apply div_le_div₀ mp.le numer (sq_pos_of_pos (half_pos mp)) halves
    _ = 4/m := by field_simp [mp.ne']; ring
    _  ≤  4*exp (-e) := by rw [exp_neg,←div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (exp_pos e) mean

end Wave3GPrivateTenRows64

#print axioms Wave3GPrivateTenRows64.raw_rows64
