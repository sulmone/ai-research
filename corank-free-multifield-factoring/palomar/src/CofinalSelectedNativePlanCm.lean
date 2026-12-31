/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalExecutablePlanCm
public import CofinalScheduledWinsCm

@[expose] public section

/-! The selected Wide literal and private queries share one index.
The clock generation is independent of the modulus. -/
noncomputable section
namespace CofinalSelectedNativePlanCm

open BitTape BitXCode Real Coppersmith IntegerInputScales
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalGeneratedRoomCm (Room)
open ScheduledNativeClockCm (generator gen)
open CofinalScheduledWinsCm (AdmittedWins coefficient)
open KalaiClassLaw (Reduced)
open AdaptiveClassDraw (Plan ideal)

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 6900000

def reference (p : Parameters) (margin : ℚ) :=
  WideEnumeratedCofinalPlanCm.query p margin 1 (by decide)

def knobs (p : Parameters) (margin : ℚ) := (reference p margin).main.knobs.tail

def probe (p : Parameters) (margin : ℚ) :=
  PrivateThenSetupCm.probeCutoff (reference p margin).main.a (reference p margin).main.b

def rest (p : Parameters) (margin : ℚ) := (reference p margin).tail

theorem private_index (p : Parameters) (margin : ℚ) (padding N : ℕ) (pos : 0 < N) :
    WideEnumeratedCofinalPlanCm.index p margin padding =
      EnumeratedScheduleCm.index
        (PlannedPrivateEntryCm.plan (privateQuery p N pos) (knobs p margin)
          (probe p margin) (rest p margin)) padding := by
  have literal := WideEnumeratedCofinalPlanCm.private_plan p margin N pos
  exact congrArg (fun t : T => EnumeratedScheduleCm.index t padding) literal.symm

theorem select (ε : ℝ) (positive : 0 < ε) :
    ∃ (target : ℝ) (g : ℕ) (room : Room target g) (ζ margin : ℚ)
        (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1) (k padding : ℕ),
      let p := CofinalExecutablePlanCm.withSlack room.parameters ζ z0 z1
      0 < target ∧ target ≤ ε ∧ 0 < (ζ:ℝ) ∧ (ζ:ℝ) ≤ 1/4000 ∧
      (ζ:ℝ)/32 ≤ ε/2 ∧ 0 < (margin:ℝ) ∧ (margin:ℝ) ≤ room.reserve ∧ 15 ≤ k ∧
      k = WideEnumeratedCofinalPlanCm.index p margin padding ∧ gen k = g ∧
      room.workRate < coefficient k ∧ coefficient k < C_m+ε/4 ∧
      ∀ N (pos : 0 < N),PrivateArrayQuotaMountCm.B (privateQuery p N pos) = room.common ∧
        PrivateArrayQuotaMountCm.slack (privateQuery p N pos) = ζ := by
  let target := min ε (1/256000:ℝ)
  have tp : 0 < target := lt_min positive (by norm_num)
  have te : target ≤ ε := min_le_left _ _
  have ts : target ≤ 1/256000 := min_le_right _ _
  obtain ⟨g,room,ζ,margin,z0,z1,k,padding,ζpos,ζfit,mp,mr,late,literal,generation,rate,outer,values⟩ :=
    CofinalExecutablePlanCm.selected target tp
  have small : (ζ:ℝ) ≤ 1/4000 := by linarith only [ζfit,ts]
  refine ⟨target,g,room,ζ,margin,z0,z1,k,padding,tp,te,ζpos,small,?_,mp,mr,late,
    literal,generation,rate,?_,values⟩
  · linarith only [ζfit,te]
  · change (BitYCutoffCm.coefficient (gen k):ℝ) < C_m+ε/4
    linarith only [outer,te]

theorem admitted (C : CofinalClockedBoundedCm.Checked) (rh : RiemannHypothesis)
    (grh : CharacterAbel.GRH) (ε : ℝ) (N k raw fuel : ℕ) (tree : Plan (Reduced N) (raw+1))
    (sampler : 3 ≤ KalaiOuterAcceptance.scale N) (H0 : 0 ≤ H N) (ζ : ℚ)
    (fit : (ζ:ℝ)/32 ≤ ε/2)
    (idealFloor : (1/25:ℝ)*((1/4:ℝ)*exp (-((ζ:ℝ)/32)*H N)) ≤ ideal tree)
    (replay : ∀ m, fuel ≤ m → ∀ x : Fin m→Bool,
      (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N) tree (List.ofFn x)).1=true →
        CofinalClockedTransportCm.Replay generator C N k (List.ofFn x)) :
    AdmittedWins C rh grh ε N k := by
  refine ⟨sampler,raw,fuel,tree,?_,replay⟩
  rw [←mul_assoc,show (1/25:ℝ)*(1/4)=1/100 by norm_num] at idealFloor
  have exponents := mul_le_mul_of_nonneg_right (neg_le_neg fit) H0
  have smaller := mul_le_mul_of_nonneg_left (exp_le_exp.mpr exponents) (by norm_num : (0:ℝ) ≤ 1/100)
  exact smaller.trans idealFloor

end CofinalSelectedNativePlanCm

#print axioms CofinalSelectedNativePlanCm.private_index
#print axioms CofinalSelectedNativePlanCm.select
#print axioms CofinalSelectedNativePlanCm.admitted
