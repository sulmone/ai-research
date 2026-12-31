/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRationalGeometryCm
public import MainMarkedRationalDeletionCm
public import Wave3GMainMarkedAllowance
public import Wave3GMainFloorRational

@[expose] public section

/-! Price the actual Main numerator and denominator cells after
deleting the entered prime. -/
noncomputable section
namespace MainMarkedRationalCellsCm

open Finset Filter Real IntegerInputScales FifthIncoming FifthChildRationalGrid
open FifthOwnRationalPopulation (rationalCutoff rationalBits numeratorCellFromRH numeratorBin
  denominatorCell denominatorBin nums dens tops mesh meshRanges rootScale scaleTop)
open RationalGridEnergy (cell)
open Wave3GPrivateTenMainInputs (width fieldHeight)
open FifthWindowCase (topBits)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 6300000

structure Cells (N q y M V : ℕ) (C : ℝ) : Prop where
  numerator : ∀ i, ((cell (childNumerators q y M V) (vkey (mesh N) M V) i).card:ℝ) ≤
    4096*(childNumerators q y M V).card/(mesh N:ℝ)
  denominator : ∀ k, ((cell (childDenominatorsAt q V) (bkey (mesh N) V) k).card:ℝ) ≤
    128*(childDenominatorsAt q V).card/(mesh N:ℝ)
  allowance : ∀ Q∈fieldPrimes M, childAllowance C q M V Q≤childReference q y M V/(4*(mesh N:ℝ)^2)

theorem reached (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop, ∀ e q : ℕ, base N B≤e → e≤topBits N → q.Prime →
      LatePrivateCutoffs.units B N<q → q≤2^levelBits N 1 →
      Cells N q (rationalCutoff N) (fieldHeight N) (width N B e) C := by
  obtain ⟨minU,number⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  filter_upwards [MainMarkedRationalGeometryCm.reached rh lo,MainMarkedRationalDeletionCm.reached rh lo,
    Wave3GMainMarkedAllowance.tag_price C C0,meshRanges,scaleTop.eventually_ge_atTop (4096*minU),
    IntegerInputScales.geometry] with N geometry deletion tag meshInfo uLarge ambient
  intro e q eLo eHi prime cutoff cap
  let M := fieldHeight N
  let V := width N B e
  let y := rationalCutoff N
  let X := numeratorEnd M V
  let J := (mesh N:ℝ)
  let u := log (X:ℝ)/log (y:ℝ)
  let A := childNumerators q y M V
  let D := childDenominatorsAt q V
  let g := geometry e q eLo eHi prime cutoff cap
  obtain ⟨half,full⟩ := deletion e q eLo eHi prime cutoff
  have qp := prime.pos
  have jp : 0 < mesh N := (by decide : 0<2).trans_le meshInfo.1
  have J0 : 0<J := Nat.cast_pos.mpr jp
  have Yp : 0<log (y:ℝ) := by
    apply log_pos
    exact Nat.one_lt_cast.mpr (show 1<2^rationalBits N from one_lt_pow₀ (by decide) (by have h := g.profile.bits; omega))
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr g.profile.positiveX
  have Xeq : tops M V 1=X := by simp [tops,X,numeratorEnd]
  have expX : (X:ℝ)=exp (u*log (y:ℝ)) := by dsimp only [u]; rw [div_mul_cancel₀ _ Yp.ne',exp_log Xp]
  have u0 : minU≤u := ((le_div_iff₀ (by norm_num : (0:ℝ)<4096)).mpr (by simpa only [mul_comm] using uLarge)).trans g.profile.low
  have u1 : rootScale N≤4096*u := by
    have h : rootScale N≤u*4096 := (div_le_iff₀ (by norm_num : (0:ℝ)<4096)).mp g.profile.low
    simpa only [mul_comm u] using h
  have u2 : u≤rootScale N := g.profile.high.trans (by
    have s : 0≤rootScale N := by unfold rootScale; exact rpow_nonneg (zero_le_one.trans ambient.1) _
    linarith only [s])
  obtain ⟨ra,rb⟩ := meshInfo.2.2 u u1 u2
  have stock := number u u0 (rationalBits N) (mesh N) M V 1 g.profile.bits meshInfo.1 (by decide)
    (Xeq.symm ▸ g.profile.positiveX) g.profile.indexLower g.profile.indexUpper (by rw [Xeq]; exact expX) ra rb
  refine ⟨?_,?_,?_⟩
  · intro i
    have sub : cell A (vkey (mesh N) M V) i⊆cell (nums y M V 1) (numeratorBin (mesh N) M V 1) i := by
      intro x hx
      obtain ⟨inA,key⟩ := mem_filter.mp hx
      change x∈childNumerators q y M V at inA
      rw [Wave3GMainFloorRational.oneNum] at inA
      obtain ⟨r,sm,_⟩ := mem_filter.mp inA
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,sm,Nat.coprime_one_right _⟩,key⟩
    have leading := (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
    have scaled := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left half (by norm_num : (0:ℝ)≤2048)) J0.le
    exact leading.trans ((stock i).trans (scaled.trans_eq (by ring)))
  · intro k
    have sub : cell D (bkey (mesh N) V) k⊆cell (dens V) (denominatorBin (mesh N) V) k := by
      intro x hx
      obtain ⟨inD,key⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp inD).1,key⟩
    have halfDen := FifthActiveRational.denominatorHalf prime g.denSupply
    have twice : ((dens V).card:ℝ)≤2*D.card := by linarith only [halfDen]
    have leading := (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
    have scaled := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left twice (by norm_num : (0:ℝ)≤64)) J0.le
    exact leading.trans ((denominatorCell rh jp g.meshFits g.width g.widthPrice k).trans (scaled.trans_eq (by ring)))
  · intro Q hQ
    have Xlo : (2/5:ℝ)*FifthOwnRationalPopulation.workScale N≤log (X:ℝ) := by
      have w0 : 0≤FifthOwnRationalPopulation.workScale N := by
        exact mul_nonneg (rpow_nonneg (zero_le_one.trans ambient.1) _) (by
          unfold H
          exact mul_nonneg (rpow_nonneg (zero_le_one.trans ambient.1) _) (zero_le_one.trans ambient.2.1))
      linarith only [g.profile.logX,w0]
    have central := tag q X (A.card:ℝ) qp g.profile.positiveX Xlo g.parentCharge full
    have den := FifthActiveRational.denominatorHalf prime g.denSupply
    have denLow : (V:ℝ)/(16*log (V:ℝ))≤D.card := by
      have h := div_le_div_of_nonneg_right g.denWhole (by norm_num : (0:ℝ)≤2)
      convert h.trans den using 1; ring
    have price := FifthActiveRational.allowanceOfCounts (C:=C*J^2) (by positivity)
      g.profile.height g.width qp hQ denLow g.residuePrice central
    have eq : childAllowance (C*J^2) q M V Q=J^2*childAllowance C q M V Q := by
      unfold childAllowance OriginalSmoothRationalGrid.allowance
      ring
    rw [eq] at price
    apply (le_div_iff₀ (by positivity : 0<4*J^2)).mpr
    nlinarith only [price]

end MainMarkedRationalCellsCm

#print axioms MainMarkedRationalCellsCm.reached
