/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveRatioCm
public import MainMarkedRationalGeometryCm
public import MainMarkedRationalDeletionCm
public import Wave3GMainFloorRational

@[expose] public section

/-! Normalize a complete band's weighted load against the ordinary
reference of each entered Main parent. -/
noncomputable section
namespace MainMarkedOctaveNormalizationCm

open Finset Filter Real IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation (nums dens rationalCutoff rationalBits workScale)
open Wave3GPrivateTenMainInputs (fieldHeight width degree)
open MainRetimedCutRecurrenceCm (base)
open FifthWindowCase (topBits)
open MainRoutedSchedule (levelBits)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales (levelY)
open Wave3GMainRetimedIdealPair (AxisBounds)
open PhysicalPointTest (ref refNonneg)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 6700000

def anchor (N e : ℕ) (B : ℚ) (q : ℕ) :=
  let V := width N B e
  MainRetimedMarkedAxisCm.axis N B (degree N) q (fieldHeight N*V) (0,V)

def population (N e : ℕ) (B : ℚ) (q : ℕ) :=
  childReference q (rationalCutoff N) (fieldHeight N) (width N B e)

def ordinary (N e e' : ℕ) (B : ℚ) (p : ℕ) : ℝ :=
  FixedContentBand.dens e' ⌊anchor N e B p⌋₊ 1

def weight (N e e' : ℕ) (B : ℚ) (p : ℕ) := 1/((p:ℝ)*population N e B p*ordinary N e e' B p)

theorem anchor_div (N e : ℕ) (B : ℚ) (q : ℕ) : anchor N e B q=anchor N e B 1/(q:ℝ) := by
  unfold anchor MainRetimedMarkedAxisCm.axis PhysicalOuterSpan.axis
  simp only [Nat.cast_one,div_one]
  ring

private theorem numerator_subset (q y M V : ℕ) : childNumerators q y M V⊆nums y M V 1 := by
  intro z hz
  rw [Wave3GMainFloorRational.oneNum] at hz
  obtain ⟨a,b,_⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨a,b,Nat.coprime_one_right _⟩

theorem population_ratio (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop, ∀ e q p : ℕ, base N B≤e → e≤topBits N → q.Prime → p.Prime →
      LatePrivateCutoffs.units B N<p → p≤2^levelBits N 1 →
      (q:ℝ)*population N e B q≤4*(p:ℝ)*population N e B p := by
  filter_upwards [MainMarkedRationalGeometryCm.reached rh lo,MainMarkedRationalDeletionCm.reached rh lo]
    with N geo deleted
  intro e q p eLo eHi qp pp above high
  let M := fieldHeight N
  let V := width N B e
  let y := rationalCutoff N
  let A := nums y M V 1
  let D := dens V
  let Ap := childNumerators p y M V
  let Dp := childDenominatorsAt p V
  have g := geo e p eLo eHi pp above high
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le g.profile.height)
  have a := (deleted e p eLo eHi pp above).1
  have b := FifthActiveRational.denominatorHalf pp g.denSupply
  have b' : (D.card:ℝ)≤2*Dp.card := by linarith only [b]
  have aq : ((childNumerators q y M V).card:ℝ)≤A.card := by exact_mod_cast card_le_card (numerator_subset q y M V)
  have bq : ((childDenominatorsAt q V).card:ℝ)≤D.card := by
    exact_mod_cast card_le_card (filter_subset (fun x => x.Coprime q) (childDenominators V))
  have h := mul_le_mul (aq.trans a) (bq.trans b') (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg Ap.card))
  have z : ((childNumerators q y M V).card:ℝ)*(childDenominatorsAt q V).card/M≤4*((Ap.card:ℝ)*Dp.card/M) := by
    apply (div_le_iff₀ m0).mpr
    rw [mul_assoc,div_mul_cancel₀ _ m0.ne']
    nlinarith only [h]
  unfold population childReference
  change (q:ℝ)*(((childNumerators q y M V).card:ℝ)*(childDenominatorsAt q V).card/(q*M))≤
    4*(p:ℝ)*((Ap.card:ℝ)*Dp.card/(p*M))
  calc
    _ = ((childNumerators q y M V).card:ℝ)*(childDenominatorsAt q V).card/M := by field_simp [q0.ne',m0.ne']
    _ ≤ 4*((Ap.card:ℝ)*Dp.card/M) := z
    _ = _ := by field_simp [p0.ne',m0.ne']

theorem normalization (rh : RiemannHypothesis) {B : ℚ} (blo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop,∀ e e' P q l : ℕ,
      base N B≤e → e≤topBits N → 64≤e' → 4≤q → q.Prime → q≤2^e' →
      l∈CompleteBandMoment.band P → LatePrivateCutoffs.units B N<l → l≤2^levelBits N 1 →
      (2:ℝ)*q*l≤anchor N e B 1 → (24/25:ℝ)*H N≤levelY e' → levelY e'≤workScale N →
      AxisBounds N e e' (anchor N e B 1) → 0<population N e B l → 0<ordinary N e e' B l →
      ∀ lo : 2^e'≤P,∀ hi : 2*P≤2^e,
      let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      weight N e e' B l * (population N e B q * ref o.ask ⌊anchor N e B q⌋₊ (fieldHeight N*width N B e)) ≤
        4*(D N)^(130:ℝ)/q := by
  filter_upwards [population_ratio rh blo,MainMarkedOctaveRatioCm.compare rh,geometry] with N pop ratio geo
  intro e e' P q l elo ehi bits q4 qp qY lBand lAbove lmax room Ylo Yhi axes popPos dPos lo hi o
  let m := population N e B q
  let a := population N e B l
  let d := ordinary N e e' B l
  let r := (D N)^(130:ℝ)
  let J := CompleteBandMoment.allowed P (fieldHeight N*width N B e)
  have qp' : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have m0 : 0 ≤ m := by unfold m population childReference; positivity
  have r0 : 0≤r := rpow_nonneg (zero_le_one.trans geo.1) _
  have lData := mem_filter.mp lBand
  have l0 : 0<(l:ℝ) := Nat.cast_pos.mpr lData.2.pos
  have P0 : 0<(P:ℝ) := Nat.cast_pos.mpr ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
  have d0 : 0 ≤ d := dPos.le
  have cap (p : ℕ) (hp : p∈J) : FixedContentBand.dens e' ⌊anchor N e B q⌋₊ p≤r*d := by
    have pData := mem_filter.mp (mem_filter.mp hp).1
    have pRange := mem_Ioc.mp pData.1
    have lRange := mem_Ioc.mp lData.1
    rw [anchor_div N e B q]
    change _≤r*FixedContentBand.dens e' ⌊anchor N e B l⌋₊ 1
    rw [anchor_div N e B l]
    exact ratio e e' q p l (anchor N e B 1) bits q4 qY pData.2.two_le (pRange.2.trans hi)
      lData.2.two_le (lRange.2.trans hi) (pRange.2.trans (Nat.mul_le_mul_left _ lRange.1.le))
      (lRange.2.trans (Nat.mul_le_mul_left _ pRange.1.le)) room Ylo Yhi axes
  have Jcard : (J.card:ℝ)≤P := by
    have sub : J⊆Ioc P (2*P) := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
    have h := card_le_card sub
    rw [Nat.card_Ioc] at h
    exact_mod_cast h.trans (by omega : 2*P-P≤P)
  have density : ref o.ask ⌊anchor N e B q⌋₊ (fieldHeight N*width N B e)≤r*d := by
    change (∑p∈J,1*FixedContentBand.dens e' ⌊anchor N e B q⌋₊ p/(p:ℝ))≤_
    simp only [one_mul]
    have sum (p : ℕ) (hp : p∈J) : FixedContentBand.dens e' ⌊anchor N e B q⌋₊ p/(p:ℝ)≤r*d/P :=
      (div_le_div_of_nonneg_right (cap p hp) (Nat.cast_nonneg _)).trans (div_le_div_of_nonneg_left
        (mul_nonneg r0 d0) P0 (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.le))
    have lead := sum_le_sum sum
    rw [sum_const,nsmul_eq_mul] at lead
    exact lead.trans ((mul_le_mul_of_nonneg_right Jcard (div_nonneg (mul_nonneg r0 d0) P0.le)).trans_eq
      (by field_simp [P0.ne']))
  have pop' := pop e q l elo ehi qp lData.2 lAbove lmax
  change (q:ℝ)*m≤4*(l:ℝ)*a at pop'
  have mBound : m≤4*(l:ℝ)*a/q := (le_div_iff₀ qp').mpr (by simpa only [mul_comm m] using pop')
  have bound := mul_le_mul mBound density (refNonneg _ _ _) (by positivity : 0≤4*(l:ℝ)*a/q)
  unfold weight
  have denom : 0<(l:ℝ)*a*d := mul_pos (mul_pos l0 popPos) dPos
  refine (mul_le_mul_of_nonneg_left bound (one_div_nonneg.mpr denom.le)).trans_eq ?_
  change (1/((l:ℝ)*a*d))*(4*(l:ℝ)*a/q*(r*d))=4*r/q
  have ha : 0<a := popPos
  have hd : 0<d := dPos
  field_simp [l0.ne',ha.ne',hd.ne',qp'.ne']

end MainMarkedOctaveNormalizationCm

#print axioms MainMarkedOctaveNormalizationCm.normalization
