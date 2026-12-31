/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCovered
public import Wave3GPrivateTenRows64

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenArray64

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open Wave3GPrivateTenBoxes Wave3GPrivateTenMask
open MainRoutedRational (lowEdge)
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open MainPrivateStoppedClassLaw KalaiPhysicalPrivateRow MainPrivateArrayTails
open Wave3GPrivateTenCenteredVisit (raw capVisits before physical_visits)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenRows64 (target raw_rows64)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 2600000
set_option maxRecDepth 14500

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def enoughRows (B ζ : ℚ) (S : Finset (Reduced (u*v))) (I : Classes u v)
    (t : Fin (raw (u*v) B ζ) → Classes u v) : Prop :=
  target (u*v) B ≤ MainPrivateQuotaRun.count (fun T => classEquiv.symm (I*T^2)∈S) t

def visitRoom (B ζ : ℚ) (I : Classes u v) (t : Fin (raw (u*v) B ζ) → Classes u v) : Prop :=
  ∀ i : Fin 10, MainPrivateQuotaRun.count
    (fun T => classEquiv.symm (I*T^2)∈quotaForms (u*v) (before i)) t ≤ capVisits (u*v) B ζ i

/-- The same actual completed class array has both 64 times the base
quota of represented rows and room in all ten visitation ceilings. -/
theorem array (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
        ∀ {k : ℕ} (hK : cap (u*v)≤2^k) (mask : Mask (u*v)),
        (∀ i, (((sourcePrimes (lowEdge i.2.val)).filter (mask i)).card:ℝ) ≤
          ((sourcePrimes (lowEdge i.2.val)).card:ℝ)/4) →
        let S := represented mask
        exp (-((ζ:ℝ)/32*H N)) ≤ singleMass hK (GoodShared S) ∧
        ∀ I : Classes u v,GoodShared S I →
          1-(4*exp (-(((B:ℝ)+3*(ζ:ℝ)/16)*H N))+10*exp (-(5*(ζ:ℝ)/32*H N))) ≤
            physicalEventMass hK (fun t => enoughRows B ζ S I t ∧ visitRoom B ζ I t) := by
  filter_upwards [raw_rows64 rh grh bp zp,physical_visits rh grh bp zp] with N rows visits
  intro odd rough u v hu hv eq k hK mask sparse S
  obtain ⟨gen,low⟩ := rows odd rough u v eq hK mask sparse
  refine ⟨gen,?_⟩
  intro I selected
  let R := fun t => enoughRows B ζ S I t
  let V := fun t => visitRoom B ζ I t
  have notR : physicalEventMass hK (fun t => ¬R t) ≤
      4*exp (-(((B:ℝ)+3*(ζ:ℝ)/16)*H N)) := by simpa only [R,enoughRows,not_le] using low I selected
  have notV : physicalEventMass hK (fun t => ¬V t) ≤ 10*exp (-(5*(ζ:ℝ)/32*H N)) := by
    simpa only [V,visitRoom,not_forall,not_le] using visits odd rough u v eq I k hK
  have sum := (mass_or hK (fun t => ¬R t) (fun t => ¬V t)).trans (add_le_add notR notV)
  have event : (fun t => ¬R t ∨ ¬V t) = (fun t => ¬(R t ∧ V t)) := by
    funext t
    exact propext (by tauto)
  rw [event,mass_not] at sum
  change _ ≤ physicalEventMass hK (fun t => R t ∧ V t)
  linarith only [sum]

end Wave3GPrivateTenArray64

#print axioms Wave3GPrivateTenArray64.array
