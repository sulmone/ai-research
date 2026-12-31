/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainCleanMaskCm
public import CofinalMainLiveDeletionDebitCm

@[expose] public section

/-! Use the same reached decoder for the actual deletion counts, the
Main pointwise admission test and the chronological private mask. -/
noncomputable section
namespace CofinalMainActualSelectedMaskCm

open BitTape Filter Finset FiniteExpectation IntegerInputScales
open BitXCode (T)
open BitYBaseCalls (Coefficients)
open BitTape.Private.Entry (Setting)
open FifthIncoming (fieldPrimes offsets envSize)
open FifthOwnRationalPopulation (points reference rationalCutoff)
open MainRoutedSchedule (levelBits)
open MainRoutedRational (lowEdge)
open Wave3GMainRoute10 (route10)
open MainRetimedCutRecurrenceCm (base)
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (band scarce)
open Wave3GPrivateTenMainInputs (law width degree fieldHeight)
open MainUnmarkedCoefficientPairCm (anchorRef)
open CofinalMainRootRequestGeometryCm (request)
open MainTenSourceGateCm (ordinary)
open MainTenSourceCleanCm (clean)
open CofinalMainChildDeletionMomentCm (childBad measured physicalLoad)
open CofinalMainChildSampleAgreementCm (nativeSeed)
open CofinalMainTotalSampleSettingCm (recover)
open CofinalMainSourceCountMasksCm (address countTail)
open CofinalMainUnionMaskPriceCm (together)
open CofinalMainPoolAdmissionCm (field onWord)
open CofinalIdealGenusFloorCm (uniformWords)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open TenScreenSchedule (A_10)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8500000

def referenceAt {N : ℕ} (B : ℚ) (n : ℕ) (i : Bin N) (p : ℕ) : ℝ :=
  let e := levelBits N (route10 i.1)
  let e' := levelBits N (route10 i.1+1)
  reference (rationalCutoff N) (fieldHeight N) (width N B e) p * anchorRef B N n e e'

def lost {N k : ℕ} (B : ℚ) (decode : ℕ→ℕ→List (Option ℤ)→Option (Setting k N))
    (z : PhysicalRootedLaw.Tape) (i : Bin N) (p : ℕ) : ℕ :=
  ((decode z.1.1 z.1.2 z.2).map (fun a=>
    (ordinary (request B a p) \ clean (request B a p) (childBad B i.1 a)).card)).getD 0

def erase {N k : ℕ} (B : ℚ) (n : ℕ) (threshold : ℝ)
    (decode : ℕ→ℕ→List (Option ℤ)→Option (Setting k N))
    (z : PhysicalRootedLaw.Tape) : Mask N :=
  fun i p=>threshold*referenceAt B n i p ≤ lost B decode z i p

theorem finite_load {N k : ℕ} (B : ℚ) (n : ℕ)
    (decode : ℕ→ℕ→List (Option ℤ)→Option (Setting k N))
    (z : PhysicalRootedLaw.Tape) (i : Bin N) :
    (∑ p∈band i,(lost B decode z i p:ℝ)/(((band i).card:ℝ)*referenceAt B n i p)) =
      physicalLoad B i.1 (lowEdge i.2.val) (referenceAt B n i) decode z := by
  cases h : decode z.1.1 z.1.2 z.2 with
  | none => simp [lost,physicalLoad,h]
  | some a => simp only [lost,physicalLoad,h,Option.map_some,Option.getD_some,measured]

theorem clean_count {N k : ℕ} (B : ℚ) (n : ℕ)
    (decode : ℕ→ℕ→List (Option ℤ)→Option (Setting k N))
    (z : PhysicalRootedLaw.Tape) (i : Bin N) (p : ℕ) (a : Setting k N)
    (selected : decode z.1.1 z.1.2 z.2=some a)
    (threshold μ : ℝ) (comparison : 4*threshold*referenceAt B n i p≤μ)
    (good : ¬erase B n threshold decode z i p) :
    ((ordinary (request B a p) \ clean (request B a p) (childBad B i.1 a)).card:ℝ)≤μ/4 := by
  have small := lt_of_not_ge good
  change (lost B decode z i p:ℝ)<threshold*referenceAt B n i p at small
  simp only [lost,selected,Option.map_some,Option.getD_some] at small
  linarith only [comparison,small]

theorem clean_field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (lpp : LPPPointCountFibres) {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε)
    {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (floorLo : A_10≤(B:ℝ)) (high : B≤24/25)
    (threshold : ℝ) (positive : 0<threshold) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] (admitted : BitInput.admissible N)
      (n k fields fuel : ℕ) (large : 64 ≤ N.size) (dn : n+2=degree N) (dim : n+2 ≤ N.size)
      (fieldFit : 4 ≤ fieldHeight N) (env : 0<envSize (fieldHeight N))
      {built : T} (good : Coefficients N n built) (numeric probes : T),
      let cg := Link1AcceptedClosure.production_character_grh grh
      let seed := nativeSeed N n admitted.2.1 fieldFit
      let decode := recover (k:=k) rh cg good numeric probes
      (field N n fields B).depth ≤ fuel →
      (∀ i : Bin N,base N B ≤ levelBits N (route10 i.1)) →
      (∀ (i : Bin N) p,p∈band i → LatePrivateCutoffs.units B N<p) →
      (∀ (i : Bin N) p,p∈band i → 0<referenceAt (N:=N) B n i p) →
      (∀ (i : Bin N) p,p∈band i → ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),
        ∀ v∈points (rationalCutoff N) (fieldHeight N) (width N B (levelBits N (route10 i.1))) p Q r,
          IsCoprime (FieldIncidences.evaluation (seed.base.form Q r) v) (FifthSourceUnit.step Q r v)) →
      (1/2:ℝ)≤(uniformWords fuel).prob (fun w=>¬scarce
        (onWord (n:=n) (fields:=fields) B
          (together (address B) (together (countTail B seed.base) (erase B n threshold decode)))
          (List.ofFn w))) := by
  filter_upwards [CofinalMainCleanMaskCm.clean rh grh threshold positive,
    CofinalMainSourceCountMasksCm.priced rh grh low high,
    CofinalMainLiveDeletionDebitCm.reached rh grh lpp ep models low floorLo high,
    MainTenSourcePoolGeometryCm.ranges high] with N clean masks measured ranges
  intro nz admitted n k fields fuel large dn dim fieldFit env built good numeric probes cg seed decode
    fits baseFit above τ0 units
  let L := law N B large env
  have pricing (i : Bin N) (p : ℕ) (inside : p∈band i) :
      L.prob (fun z=>address B z i p)≤(D N)^(-8*IntegerInputScales.B N) ∧
      L.prob (fun z=>countTail B seed.base z i p)≤(D N)^(-6*IntegerInputScales.B N) := by
    have range := ranges i.1 i.2.val i.2.property
    have bound := (range.2.1 p inside).1
    exact masks n dn large env seed.base i p inside (baseFit i) (above i p inside) bound (units i p inside)
  refine clean admitted.2.1 admitted.2.2.1 n fields fuel B large dn dim fieldFit env seed.base
    (erase B n threshold decode) (lost B decode) (referenceAt (N:=N) B n) fits
    (fun i p inside=>(pricing i p inside).1) (fun i p inside=>(pricing i p inside).2)
    τ0 (fun _ _ _ _ _ h=>h) ?_
  intro i
  have passed := measured admitted fieldFit n k dn good large env numeric probes i.1 i.2.val i.2.property
  have same := L.congr (fun z _=>finite_load B n decode z i)
  rw [same]
  exact passed

end CofinalMainActualSelectedMaskCm

#print axioms CofinalMainActualSelectedMaskCm.finite_load
#print axioms CofinalMainActualSelectedMaskCm.clean_count
#print axioms CofinalMainActualSelectedMaskCm.clean_field
