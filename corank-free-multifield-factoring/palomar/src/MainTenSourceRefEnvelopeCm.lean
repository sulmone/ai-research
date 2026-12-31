/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourcePairGeometryCm
public import MainTenSourcePointBridgeCm
public import Wave3GMainRetimedRefCompare
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainRetimedPairAt

@[expose] public section

/-! Compare literal scalar references on one unmarked routed
source strip, with its retimed field and its printed cutoff. -/
noncomputable section
namespace MainTenSourceRefEnvelopeCm

open Filter Real IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop points)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (δ degree fieldHeight width sigma sigma_pos)
open MainRetimedCutRecurrenceCm (base)
open MainRetimedMarkedReserveCm (level)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GMainRetimedSite (siteOf radius)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open private scalarRef from Wave3GMainRetimedPairAt
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6900000

theorem compare (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) {n y p Q r : ℕ},
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → base N B ≤ e → LatePrivateCutoffs.units B N < p → p ≤ 2^e →
      p.Prime → Q∈fieldPrimes M → r∈offsets M →
      ∀ (v w : ℕ×ℕ),v∈points y M V p Q r → w∈points y M V p Q r →
      let h := fun u=>(FifthSourceUnit.step Q r u).natAbs
      let X := fun u=>radius B N n 1 (h u) u
      let o : Mode e e' 1 zero_lt_one := .ordinary
      let d := fun u=>ref o.ask ⌊X u⌋₊ (h u)
      exp (-H N) ≤ d v ∧ d v ≤ AuxiliaryOuterBand.factor 1*d w := by
  have dp : 0 < δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [MainTenSourcePairGeometryCm.reached rh lo hi,MainMarkedEarlyLevelCm.geometry hi,
    Wave3GMainRetimedRefCompare.compare rh grh 1 zero_lt_one,
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds (show δ<1 by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1000,InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N phys levels compare dim scale time big
  intro i n y p Q r j e e' M V deg elo above pcap pp hQ hr v w hv hw h X o d
  have j5 : j ≤ 5 := by fin_cases i <;> decide
  obtain ⟨eq,eq',_,_,_,_,yl,yh,_,_,_⟩ := levels j (by omega)
  change level N B j=e at eq
  change level N B (j+1)=e' at eq'
  have Yeq : levelY e'=E e' := by simp [levelY,E,log_pow]
  have H0 : 0 ≤ H N := by linarith only [time]
  have YL : (24/25:ℝ)*H N ≤ levelY e' := by
    rw [Yeq,←eq']
    exact (mul_le_mul_of_nonneg_right (by norm_num) H0).trans yl
  have YH : levelY e' ≤ workScale N := by rwa [Yeq,←eq']
  let pv := MainTenSourcePointBridgeCm.unmarked pp hQ hr hv
  let pw := MainTenSourcePointBridgeCm.unmarked pp hQ hr hw
  let left := siteOf pv
  let right := siteOf pw
  have W (u : ℕ×ℕ) (pu : FifthChildAlgebra.PointData 1 (max p y) M V Q r (0:ZMod 1) u) :
      (h u ≤ N) ∧ 0<X u ∧ 13 ≤ ⌊X u⌋₊ ∧
        Wave3GMainRetimedIdealPair.AxisBounds N e e' (X u) := by
    let pt := siteOf pu
    have hEq : h u=pt.h := rfl
    have aEq : X u=MainRetimedMarkedAxisCm.axis N B (degree N) 1 pt.h u := by
      unfold X radius MainRetimedMarkedAxisCm.axis
      rw [hEq,deg]
    have den : 0<u.2 := (Nat.zero_le _).trans_lt pu.below
    have V1 : (1:ℝ) ≤ V := Nat.one_le_cast.mpr (den.trans_le pt.right)
    have volume : ((1:ℕ):ℝ)/1 ≤ 8*(V:ℝ)^2 := by rw [Nat.cast_one]; nlinarith only [one_le_pow₀ (n:=2) V1]
    have reached := phys j (by omega : j < 6) p pt.h 1 1 u
      (eq.symm ▸ elo) above (eq.symm ▸ pcap) (by decide) (by norm_num) le_rfl (eq.symm ▸ volume)
      pt.pos (eq.symm ▸ pt.low) (eq.symm ▸ pt.high) den pu.below.le (eq.symm ▸ pt.left) (eq.symm ▸ pt.right)
    rw [eq,eq',←aEq] at reached
    have floor : 13 ≤ ⌊X u⌋₊ := reached.2.2.2.1
    have pos : 0<X u := by
      by_contra! no
      rw [Nat.floor_of_nonpos no] at floor
      omega
    exact ⟨reached.1,pos,reached.2.2.2.1,reached.2.2.2.2.1⟩
  obtain ⟨lN,l0,l13,lAxis⟩ := W v pv
  obtain ⟨rN,r0,r13,rAxis⟩ := W w pw
  have l2 : 2 ≤ X v := (Nat.le_floor_iff l0.le).mp (by omega : 2 ≤ ⌊X v⌋₊)
  have r2 : 2 ≤ X w := (Nat.le_floor_iff r0.le).mp (by omega : 2 ≤ ⌊X w⌋₊)
  have M0 : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have V0 : 0<V := Nat.pow_pos (by decide)
  let c := 8*(N.size:ℝ)^11*(sigma N B:ℝ)/((1:ℕ):ℝ)
  have c0 : 0<c := by
    have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le big)
    have σ0 : 0<(sigma N B:ℝ) := Nat.cast_pos.mpr (sigma_pos B big)
    unfold c
    positivity
  have R0 : 0<rootScale N := zero_lt_one.trans_le scale
  have du : ((n+2:ℕ):ℝ) ≤ 2048*rootScale N := by
    rw [deg]
    have a := ((div_lt_iff₀ R0).mp dim).le
    change (degree N:ℝ) ≤ 1*rootScale N at a
    linarith only [a,R0.le]
  have h1 := scalarRef l0 l13 lAxis H0
  have h2 := compare (n+2) e e' c right left o M0 V0 (by omega) du c0 rN YL YH r2 l2 rAxis lAxis
  exact ⟨h1, h2⟩

end MainTenSourceRefEnvelopeCm

#print axioms MainTenSourceRefEnvelopeCm.compare
