/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCenteredPrefixMass
public import Wave3GPrivateTenAggregate

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenCenteredVisit

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalPrivateRow MainPrivateStoppedClassLaw MainPrivateArrayTails
open Wave3GPrivateTenRates Wave3GPrivateTenCenteredPrefix Wave3GPrivateTenCenteredPrefixMass
open scoped Classical Topology

set_option maxHeartbeats 2600000

def rawRate (B ζ : ℚ) : ℚ := B+10*(92/1155)+ζ/4
def raw (N : ℕ) (B ζ : ℚ) : ℕ := LatePrivateCutoffs.units (rawRate B ζ) N
def capVisits (N : ℕ) (B ζ : ℚ) (i : Fin 10) : ℕ := visits N (B+ζ/2) i

/-- Prefixes consist of the screens which can already have passed when
the indexed task is opened. -/
def before (i : Fin 10) : Finset (Fin 10) := Iio i

theorem before_card (i : Fin 10) : (before i).card = i.val := Fin.card_Iio i

/-- All ten visit ceilings hold with high probability on the
physical class array, for the verified ten-window prefix tests. The
retained row lower bound is a separate event. -/
theorem physical_visits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
    ∀ u v : ℕ, ∀ [Fact (2<u)] [Fact (2<v)], u*v=N →
    ∀ (I : Classes u v) (b : ℕ) (hK : cap (u*v)≤2^b),
      physicalEventMass hK
        (fun t : Fin (raw (u*v) B ζ) → Classes u v => ∃ i : Fin 10,
          capVisits (u*v) B ζ i < MainPrivateQuotaRun.count
            (fun T : Classes u v => classEquiv.symm (I*T^2)∈quotaForms (u*v) (before i)) t)
        ≤ 10*exp (-(5*(ζ:ℝ)/32*H N)) := by
  let ε : ℝ := (ζ:ℝ)/32
  have ep : 0<ε := by positivity
  have rpos : (0:ℝ)<rawRate B ζ := by unfold rawRate; push_cast; linarith only [bp,zp]
  have vpos (i : Fin 10) : (0:ℝ)<visitRate (B+ζ/2) i := by
    have h : (i.val:ℝ)≤10 := Nat.cast_le.mpr i.isLt.le
    unfold visitRate
    push_cast
    linarith only [bp,zp,h]
  have rawLimit := (LatePrivateCutoffs.units_limit rpos).eventually
    (gt_mem_nhds (show (rawRate B ζ:ℝ)<(rawRate B ζ:ℝ)+ε by linarith only [ep]))
  have visitLimit (i : Fin 10) :=
    (LatePrivateCutoffs.units_limit (vpos i)).eventually
      (lt_mem_nhds (show (visitRate (B+ζ/2) i:ℝ)-ε<(visitRate (B+ζ/2) i:ℝ) by linarith only [ep]))
  filter_upwards [rawLimit,eventually_all.mpr visitLimit,prefix_physical rh grh ep,
    timeTop.eventually_gt_atTop 0] with N fuel limits priced Hp
  intro odd rough u v hu hv eq I b hK
  subst N
  let n := u*v
  have r0 : 0<(raw n B ζ:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rCap : (raw n B ζ:ℝ)≤exp (((rawRate B ζ:ℝ)+ε)*H n) :=
    (log_le_iff_le_exp r0).mp ((div_lt_iff₀ Hp).mp fuel).le
  have individual (i : Fin 10) :
      physicalEventMass hK
        (fun t : Fin (raw n B ζ) → Classes u v =>
          capVisits n B ζ i<MainPrivateQuotaRun.count
            (fun T : Classes u v=>classEquiv.symm (I*T^2)∈quotaForms n (before i)) t)
        ≤ exp (-(5*(ζ:ℝ)/32*H n)) := by
    let P := fun T : Classes u v => classEquiv.symm (I*T^2)∈quotaForms n (before i)
    have price := priced odd rough u v rfl (before i) I b hK
    have p0 : 0 ≤ singleMass hK P := by
      unfold P singleMass
      exact sum_nonneg fun t _ => by
        split
        · exact MainPrivateJointSign.pointWeight_nonneg hK t
        · exact le_rfl
    have posCap : 0 < (capVisits n B ζ i : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have reserve : exp (((visitRate (B+ζ/2) i:ℝ)-ε)*H n)≤capVisits n B ζ i :=
      (exp_le_exp.mpr ((lt_div_iff₀ Hp).mp (limits i)).le).trans_eq (exp_log posCap)
    apply (too_many hK P (capVisits n B ζ i)).trans
    calc
      _ ≤ (exp (((rawRate B ζ:ℝ)+ε)*H n)*exp ((-((before i).card:ℝ)*(92/1155)+ε)*H n))/
          exp (((visitRate (B+ζ/2) i:ℝ)-ε)*H n) := by
        apply div_le_div₀ (by positivity) (mul_le_mul rCap price p0 (by positivity)) (by positivity)
        linarith only [reserve]
      _ = _ := by
        rw [←exp_add,←exp_sub,before_card]
        congr 1
        unfold rawRate visitRate
        push_cast
        dsimp only [ε]
        ring
  dsimp only [n] at individual
  exact (mass_exists hK _).trans ((sum_le_sum fun i _=>individual i).trans_eq (by
    simp [sum_const,nsmul_eq_mul]))

end Wave3GPrivateTenCenteredVisit

#print axioms Wave3GPrivateTenCenteredVisit.physical_visits
