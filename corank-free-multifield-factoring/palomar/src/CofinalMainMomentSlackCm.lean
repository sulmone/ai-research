/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainActualMomentMaskCm

@[expose] public section

/-! The root moment has enough strict exponent room for the sum of
the existing child debit and numeric recognition debit. -/
noncomputable section
namespace CofinalMainMomentSlackCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthWindowCase (topBits)
open FifthOwnRationalPopulation (rationalCutoff reference)
open Wave3GMainRetimedIncidence (load rawLoss)
open Wave3GPrivateTenMainInputs (law fieldHeight degree width)
open MainRetimedCutRecurrenceCm (base)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenCentered (bands)
open MainMarkedLateTotalErasureCm (Key children)
open MainUnmarkedCoefficientPairCm (anchorRef)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8300000

private theorem allowance (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ x y : ℝ,x≤(D N)^(3:ℝ) →
      y≤2*(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
      (D N)^C*sqrt x*sqrt y≤(D N)^(-IntegerInputScales.B N) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (4*C+10))
  filter_upwards [(InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop m,
    IntegerInputScales.geometry,Dtop.eventually_ge_atTop 2] with N size geo d2
  intro x y hx hy
  let d := D N
  let s := IntegerInputScales.B N
  have dp := zero_lt_one.trans_le geo.1
  have enough : 4*C+10 ≤ s := by
    have h : (m:ℝ) ≤ N.size.size := Nat.cast_le.mpr size
    have ds : (1:ℝ) ≤ 10 + (N.size.size : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N.size.size]
    have z := le_self_pow₀ ds (n:=3) (by decide)
    have h' : (m:ℝ)≤10+N.size.size := by linarith only [h]
    exact ((le_max_right _ _).trans hm).trans (h'.trans z)
  have rootTwo : sqrt 2 ≤ d := by
    have le : (2:ℝ) ≤ d^2 := by nlinarith only [d2,sq_nonneg (d-1)]
    exact (sqrt_le_sqrt le).trans_eq (sqrt_sq dp.le)
  calc
    _ ≤ d^C*sqrt (d^(3:ℝ))*sqrt (2*d^(-(5/2:ℝ)*s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) (rpow_nonneg dp.le _))
        (sqrt_le_sqrt hy) (sqrt_nonneg _) (mul_nonneg (rpow_nonneg dp.le _) (sqrt_nonneg _))
    _ = (d^C*sqrt 2)*sqrt (d^(3:ℝ))*sqrt (d^(-(5/2:ℝ)*s)) := by
      rw [sqrt_mul (by norm_num : (0:ℝ)≤2)]
      ring
    _ ≤ d^(C+1)*sqrt (d^(3:ℝ))*sqrt (d^(-(5/2:ℝ)*s)) := by
      have base : d^C*sqrt 2 ≤ d^(C+1) := by
        calc
          _ ≤ d^C*d := mul_le_mul_of_nonneg_left rootTwo (rpow_nonneg dp.le _)
          _ = _ := by nth_rw 2 [←rpow_one d]; rw [←rpow_add dp]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right base (sqrt_nonneg _)) (sqrt_nonneg _)
    _ = d^(C+1+3/2-(5/4:ℝ)*s) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul dp.le,←rpow_mul dp.le,←rpow_add dp,←rpow_add dp]
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [enough])

theorem measured (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) e' (m : Key B N e'→ℝ),
      e' ≤ topBits N →
      (∑q : Key B N e',m q/q.val)≤2*(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
      (D N)^C*sqrt (∑q : Key B N e',(1:ℝ)/q.val)*sqrt (∑q : Key B N e',m q/q.val)≤
        (D N)^(-IntegerInputScales.B N) := by
  filter_upwards [allowance C,MainMarkedHarmonicCm.rate] with N rate harmonic
  intro B e' m bound h
  let S := children B N e'
  have sub : S⊆Icc 1 (2^e') := fun q hq=>mem_Icc.mpr
    ⟨(mem_filter.mp hq).2.pos,(mem_Ioc.mp (mem_filter.mp hq).1).2⟩
  have amount : (∑q : Key B N e',(1:ℝ)/q.val)≤(D N)^(3:ℝ) := by
    rw [show (univ : Finset (Key B N e'))=S.attach from Finset.univ_eq_attach S,
      sum_attach S (fun q=>(1:ℝ)/q)]
    exact harmonic e' bound S sub
  exact rate _ _ amount h

theorem priced (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n y b V P e' : ℕ},
      (bounds : e' ≤ topBits N) → ∀ (τ : ℕ→ℝ)
      (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N)) (_deg : degree N=n+2)
      (_yp : y ≤ P)
      (_qQ : ∀ Q∈fieldPrimes (fieldHeight N),∀ q : Key B N e',q.val<Q)
      (_qV : ∀ q : Key B N e',q.val ≤ V/2)
      (_qN : ∀ q : Key B N e',¬q.val∣N)
      (_τ0 : ∀ p∈sourcePrimes P,0≤τ p)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2))
      (_anchor : ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),
        FieldIncidences.evaluation (f Q r) (r,Q) = (N:ℤ))
      (bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop),
        let L := law N B large env
        let moment := fun (q : Key B N e') (z : PhysicalRootedLaw.Tape×ZMod q.val) =>
          load y b (fieldHeight N) V P τ f z.1.1.1 z.1.1.2 z.2 z.1.2
        let failures := fun q : Key B N e' => PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
          (fun z=>if bad q z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)
        (∀ q,PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f) (fun z=>(moment q z)^2)≤((D N)^C/q.val)^2) →
        (∑ q,failures q/q.val)≤2*(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
        L.mean (fun z=>rawLoss (fun q : Key B N e'=>q.val) bad n y b (fieldHeight N) V P
          z.1.1 z.1.2 τ (f z.1.1 z.1.2) z.2)≤(D N)^(-IntegerInputScales.B N) := by
  filter_upwards [measured C,IntegerInputScales.geometry] with N paid geo
  intro B n y b V P e' bounds τ large env deg yp qQ qV qN τ0 f anchor bad L moment failures energy harmonic
  have charge := MainTenSourceErasureCm.lossBudget (fun q : Key B N e'=>q.val) bad τ large env deg
    yp qQ qV qN τ0 f anchor ((D N)^C) (Real.rpow_nonneg (zero_le_one.trans geo.1) _) energy
  exact charge.trans (paid B e' failures bounds harmonic)

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) (s n : ℕ),s∈bands N i →
      let e := levelBits N (route10 i)
      let e' := levelBits N (route10 i+1)
      let P := 2^(s-1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      let τ := fun p=>reference y M V p * anchorRef B N n e e'
      n+2=degree N → base N B ≤ e → y ≤ P →
      ∀ (large : 64 ≤ N.size) (env : 0<envSize M) {g : Polynomial (ZMod 2)}
        (family : BaseFamily N n M g), Irreducible g → g.Monic → g.natDegree=n+2 →
        (∀ p∈sourcePrimes P,N.Coprime p) →
        (∀ l : ℕ,l.Prime → l ≤ y → ¬l∣N) →
        (∀ q : Key B N e',2<q.val ∧ ¬q.val∣N) →
        (∀ p∈sourcePrimes P,0≤τ p) →
        (∀ Q∈fieldPrimes M,∀ r∈offsets M,FieldIncidences.evaluation (family.form Q r) (r,Q)=(N:ℤ)) →
        ∀ bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop,
        let L := law N B large env
        (∑ q : Key B N e',PhysicalRootedLaw.count L (PhysicalRootedLaw.mark family.form)
          (fun z=>if bad q z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val)≤
          2*(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
        L.mean (fun z=>rawLoss (fun q : Key B N e'=>q.val) bad n y (2^e') M V P
          z.1.1 z.1.2 τ (family.form z.1.1 z.1.2) z.2)≤(D N)^(-IntegerInputScales.B N) := by
  filter_upwards [priced 300608,MainUnmarkedSecondMomentActualCm.reached rh grh low high,
    MainMarkedEarlyLevelCm.geometry high,CofinalReachedMainSourceCm.field_above_top]
    with N charged moment geometry fieldBound
  intro i s n hs e e' P M V y τ deg baseFit yP large env g family irr monic binary cop rough child τ0 anchor bad L harmonic
  have route : route10 i < 6 := by fin_cases i <;> decide
  obtain ⟨eq,eq',down,top,room,_,_,_,_,_,_⟩ := geometry (route10 i) route
  change MainRetimedMarkedReserveCm.level N B (route10 i)=e at eq
  change MainRetimedMarkedReserveCm.level N B (route10 i+1)=e' at eq'
  rw [eq,eq'] at down
  rw [eq] at top
  rw [eq,eq'] at room
  have horizon : e' ≤ topBits N := down.trans top
  have qcap (q : Key B N e') : q.val≤2^e' := (mem_Ioc.mp (mem_filter.mp q.property).1).2
  have qbase (q : Key B N e') : LatePrivateCutoffs.units B N<q.val := (mem_Ioc.mp (mem_filter.mp q.property).1).1
  apply charged horizon τ large env deg.symm yP
    (fun Q hQ q=>((qcap q).trans (Nat.pow_le_pow_right (by decide) horizon)).trans_lt (fieldBound Q hQ))
    (fun q=>(qcap q).trans room) (fun q=>(child q).2) τ0 family.form anchor bad _ harmonic
  intro q
  exact moment i s n q.val hs deg baseFit (child q).1 (qbase q) (qcap q) large env family
    irr monic binary cop rough

end CofinalMainMomentSlackCm

#print axioms CofinalMainMomentSlackCm.reached
