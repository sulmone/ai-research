/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCleanUniformArrayCm
public import CofinalIdealPrivatePrefixCm

@[expose] public section

/-! Admission observes the Main field on the same fair suffix left by the
actual private screens, on the chronological word used by the plan. -/
noncomputable section
namespace CofinalChronologicalCleanAdmissionCm

open Filter Real IntegerInputScales FiniteExpectation
open KalaiClassLaw (cap Reduced)
open KalaiCompositeRow (Classes classEquiv)
open FairStoppedSuffix (Reader)
open CofinalIdealWinningFloorCm (Seeded Word)
open CofinalIdealGenusFloorCm (swap uniformWords)
open CofinalIdealPrivatePrefixCm (Result screens)
open CofinalPrivateHistoryPlanCm (empty)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenReachedArray64 (hit)
open Wave3GPrivateTenArray64 (visitRoom)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (scarce)
open PrivateVirtualUniform (prob prob_equiv)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 7700000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def screen_prefix (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {n : ℕ}
    (t : Fin (n+1)→Classes u v) : Reader Result :=
  screens rh grh (classEquiv.symm (t 0)) (fun i=>classEquiv.symm (t i.succ)) empty

def admitted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B ζ : ℚ) (before fresh : ℕ) (mask : List Bool→Mask (u*v))
    (x : Seeded (Classes u v) (raw (u*v) B ζ) (before+fresh)) : Prop :=
  let t := Fin.cons x.1 x.2.1
  ∃ result tail,(screen_prefix rh grh t).read (List.ofFn x.2.2)=some (result,tail) ∧
    hit B ζ (mask (tail.take fresh)) t

theorem quota (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B ζ : ℚ) (before fresh : ℕ) (mask : List Bool→Mask (u*v))
    (x : Seeded (Classes u v) (raw (u*v) B ζ) (before+fresh))
    (admit : admitted rh grh B ζ before fresh mask x) : visitRoom B ζ x.1 x.2.1 := by
  obtain ⟨_,_tail,_,data⟩ := admit
  have seen := data.2.2
  simpa only [Fin.cons_zero,Fin.cons_succ] using seen

theorem mass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B ζ : ℚ) (before fresh : ℕ) (mask : List Bool→Mask (u*v))
    (fits : ∀ t : Fin (raw (u*v) B ζ+1)→Classes u v,(screen_prefix rh grh t).depth≤before) :
    prob (admitted rh grh B ζ before fresh mask) =
      (uniformWords fresh).mean (fun word=>prob (hit B ζ (mask (List.ofFn word)))) := by
  let e := (swap (Classes u v) (raw (u*v) B ζ) (before+fresh)).trans (Equiv.prodComm _ _)
  have identified := prob_equiv e (fun x : (Fin (raw (u*v) B ζ+1)→Classes u v) × Word (before+fresh)=>
      ∃ a tail,(screen_prefix rh grh x.1).read (List.ofFn x.2)=some (a,tail) ∧
        hit B ζ (mask (tail.take fresh)) x.1)
  change prob (admitted rh grh B ζ before fresh mask) = _ at identified
  rw [identified]
  exact CofinalIdealGenusFloorCm.chronological_admitted_mass B ζ before fresh (screen_prefix rh grh) fits mask

omit [Fact (2<u)] [Fact (2<v)] in
theorem floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
      ∀ {k : ℕ}, cap (u*v)≤2^k →
      ∀ (before fresh : ℕ) (mask : List Bool→Mask (u*v)),
        let cg := Link1AcceptedClosure.production_character_grh grh
        (∀ t : Fin (raw (u*v) B ζ+1)→Classes u v,(screen_prefix rh cg t).depth≤before) →
        (1/2:ℝ)≤(uniformWords fresh).prob (fun word=>¬scarce (mask (List.ofFn word))) →
        (1/4:ℝ)*exp (-((ζ:ℝ)/32*H N))≤prob (admitted rh cg B ζ before fresh mask) := by
  filter_upwards [CofinalCleanUniformArrayCm.floor rh grh bp zp] with N priced
  intro odd rough u v _ _ same k capFits before fresh mask cg fits clean
  rw [mass rh cg B ζ before fresh mask fits]
  exact priced odd rough u v same capFits (Word fresh) (uniformWords fresh)
    (fun word=>mask (List.ofFn word)) clean

end CofinalChronologicalCleanAdmissionCm

#print axioms CofinalChronologicalCleanAdmissionCm.quota
#print axioms CofinalChronologicalCleanAdmissionCm.mass
#print axioms CofinalChronologicalCleanAdmissionCm.floor
