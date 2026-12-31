/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenVerifiedRiskCm
public import CofinalIdealPrivatePrefixCm
public import CofinalIdealWinningFloorCm
public import Wave3GPrivateTenPaidProbability
public import Batteries.Tactic.OpenPrivate
import all Wave3GPrivateTenPaidProbability

@[expose] public section

/-! Charge the actual rejected screens for any norm that a later Main field
can represent. The failure observer reads only the private prefix. -/
noncomputable section
namespace CofinalPrivateScreenDebitCm

open BitTape Filter Real IntegerInputScales
open FairStoppedSuffix FairStoppedSuffix.Reader
open KalaiClassLaw (Reduced)
open Wave3GPrivateTenMask (Mask represented)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open NumericPrivatePlanLawCm (screen)
open TenScreenReportSafetyCm (debit)
open private affordable from Wave3GPrivateTenPaidProbability
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7900000

def eligible (N a : ℕ) : Prop := ∃ mask : Mask N, ∃ z : Reduced N, z∈represented mask ∧ z.a=a

def missing (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ} (I : Reduced N) :
    {n : ℕ}→(Fin n→Reduced N)→Reader Bool
  | 0,_=>.done false
  | _n+1,draws=>match BitTape.Private.Endpoint.result I (draws 0) with
    | .factor _ =>.done false
    | .accepted row=>
      if p : 0<row.endpoint.a then
        (screen rh grh row p).bind fun out=>
          if eligible N row.endpoint.a ∧ out=none then .done true
          else missing rh grh I (fun i=>draws i.succ)
      else .done false

def cost (b : Bool) : ℝ := if b then 1 else 0

private theorem local_risk {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (risk : ∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
      ∀ s : MainPrivateScreenReports.State z.a,
      (ConfigurablePrivateScreenReaderCm.reader rh grh N (List.ofFn (TenScreenNumericCm.window N)) s).mean
        TenScreenReaderRiskCm.rejected≤10*debit N)
    (row : PrivateChronological.Row N) (positive : 0<row.endpoint.a)
    (found : eligible N row.endpoint.a) :
    (screen rh grh row positive).mean TenScreenReaderRiskCm.rejected≤10*debit N := by
  obtain ⟨mask,z,member,same⟩ := found
  have result (x : ℕ) (pos : 0<x) (observed : z.a=x) :
      (ConfigurablePrivateScreenReaderCm.reader rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (MainPrivateScreenReports.initial x pos)).mean TenScreenReaderRiskCm.rejected≤10*debit N := by
    subst x
    exact risk mask z member _
  exact result row.endpoint.a positive same

theorem array_bound {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (risk : ∀ (mask : Mask N) (z : Reduced N),z∈represented mask →
      ∀ s : MainPrivateScreenReports.State z.a,
      (ConfigurablePrivateScreenReaderCm.reader rh grh N (List.ofFn (TenScreenNumericCm.window N)) s).mean
        TenScreenReaderRiskCm.rejected≤10*debit N)
    (I : Reduced N) {n : ℕ} (draws : Fin n→Reduced N) :
    (missing rh grh I draws).mean cost≤(n:ℝ)*(10*debit N) := by
  have per : 0≤10*debit N := by unfold debit; positivity
  induction n with
  | zero => simp [missing,Reader.mean,cost]
  | succ n ih =>
    have tailBound : (missing rh grh I (fun i : Fin n=>draws i.succ)).mean cost≤n*(10*debit N) := ih _
    have tailPos : (0:ℝ)≤n*(10*debit N) := mul_nonneg (Nat.cast_nonneg _) per
    have totalPos : (0:ℝ)≤((n+1:ℕ):ℝ)*(10*debit N) := mul_nonneg (Nat.cast_nonneg _) per
    cases endpoint : BitTape.Private.Endpoint.result I (draws 0) with
    | factor d => simpa only [missing,endpoint,Reader.mean,cost,Bool.false_eq_true,ite_false] using totalPos
    | accepted row =>
      by_cases positive : 0<row.endpoint.a
      · simp only [missing,endpoint,dite_eq_left positive,Reader.mean_bind]
        let screenRead := screen rh grh row positive
        let pay := fun a : Option (MainPrivateScreenReports.State row.endpoint.a) =>
          if eligible N row.endpoint.a then TenScreenReaderRiskCm.rejected a else 0
        have localCharge : screenRead.mean pay≤10*debit N := by
          by_cases found : eligible N row.endpoint.a
          · simpa only [pay,ite_eq_left found,screenRead] using local_risk rh grh risk row positive found
          · simpa only [pay,ite_eq_right found,Reader.mean_const] using per
        have transition (a : Option (MainPrivateScreenReports.State row.endpoint.a)) :
            (if eligible N row.endpoint.a ∧ a=none then Reader.done true
              else missing rh grh I (fun i : Fin n=>draws i.succ)).mean cost≤pay a+n*(10*debit N) := by
          by_cases found : eligible N row.endpoint.a
          · cases a with
            | none => simp [found,pay,Reader.mean,cost,TenScreenReaderRiskCm.rejected,tailPos]
            | some confirmed =>
              simpa only [found,Option.some_ne_none,and_false,ite_false,pay,ite_true,TenScreenReaderRiskCm.rejected,
                Option.isSome_some,zero_add] using tailBound
          · simpa only [found,false_and,ite_false,pay,zero_add] using tailBound
        calc
          _ ≤ screenRead.mean (fun a=>pay a+n*(10*debit N)) :=
            RoughFieldProbeComposition.mean_mono_reached _ _ _ (fun a _=>transition a)
          _ = screenRead.mean pay+n*(10*debit N) := by rw [Reader.mean_add,Reader.mean_const]
          _ ≤ (10*debit N)+n*(10*debit N) := add_le_add localCharge (le_refl _)
          _ = _ := by push_cast; ring
      · simpa only [missing,endpoint,dite_eq_right positive,Reader.mean,cost,Bool.false_eq_true,ite_false] using totalPos

theorem finite (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {B ζ : ℚ}
    (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) (small : (rawRate B ζ:ℝ)<3) :
    ∀ᶠ N : ℕ in atTop,∀ (I : Reduced N) (draws : Fin (raw N B ζ)→Reduced N) (fuel : ℕ),
      let R := missing rh grh I draws
      R.depth≤fuel →
      PrivateVirtualUniform.prob (fun word : Fin fuel→Bool =>
        CofinalIdealWinningFloorCm.readEvent R (fun flag=>flag=true) (List.ofFn word))≤exp (-H N) := by
  let fibres := CantorPointCountFibres.publishedFibres (BitGenusVerifiedHandoff.pointCount rh grh)
  let models := BitVeluFamilyCompositeSource.target grh BitEllipticCMTrace.existence
  filter_upwards [TenScreenReaderRiskCm.represented_scan_risk rh grh fibres
    EllipticEpsteinTarget.triplePrice_pos models,affordable bp zp small] with N risk time
  intro I draws fuel R fits
  rw [CofinalIdealWinningFloorCm.read_mass R (fun flag=>flag=true) fuel fits]
  have same : (fun flag : Bool=>PrivateVirtualUniform.indicator (flag=true))=cost := by
    funext flag
    cases flag <;> simp [PrivateVirtualUniform.indicator,cost]
  rw [same]
  have priced := array_bound rh grh risk I draws
  apply priced.trans
  unfold debit
  convert time using 1
  ring

end CofinalPrivateScreenDebitCm

#print axioms CofinalPrivateScreenDebitCm.array_bound
#print axioms CofinalPrivateScreenDebitCm.finite
