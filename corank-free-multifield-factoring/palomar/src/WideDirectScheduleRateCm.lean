/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectReportGeometryCm
public import WideDirectResidentBoundCm
public import Batteries.Tactic.OpenPrivate
import all WideAuxCarrierMountCm

@[expose] public section

/-! Size the literal 26-frame schedule and its reached field height.
The fixed rounded exponents give subexponential numeral widths. -/
noncomputable section
namespace WideDirectScheduleRateCm

open Filter Real BitTape IntegerInputScales
open BitYBackend (Rate Cost)
open BitAuxiliaryNumberSchedule (Frame)
open AuxiliaryPrintedScales (alphabet alphabetScale height)
open WideAuxNumericScheduleCm (Rates mount first frame schedule auxiliary threshold)
open RetimedWideGeometryCm (degreeRate rationalCap)
open FifthOwnRationalPopulation (rationalCutoff timeTop)
open private first_limit from WideAuxCarrierMountCm
open scoped Topology

set_option maxRecDepth 32000
set_option maxHeartbeats 6300000

def frameRoom (R : Frame) := R.width.size+R.parent.size+R.child.size

def room (r : Rates) (N d : ℕ) :=
  frameRoom (first r N d) + ((List.finRange 25).map (fun i=>frameRoom (frame r N d i.val))).sum +
    (rationalCutoff N).size

private theorem entry_le_sum (xs : List ℕ) (n : ℕ) (mem : n∈xs) : n≤xs.sum := by
  induction xs with
  | nil => cases mem
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · subst n
      exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

theorem fits (r : Rates) {N : ℕ} (f : Public.Field N) {R : Frame} (active : (mount r f).field.Active R) :
    R.width.size≤room r N f.d ∧ R.parent.size≤room r N f.d ∧ R.child.size≤room r N f.d := by
  have le : frameRoom R≤room r N f.d := by
    change R∈first r N f.d::List.ofFn (fun i : Fin 25=>frame r N f.d i.val) at active
    rcases List.mem_cons.mp active with head|rest
    · subst R
      unfold room
      omega
    · obtain ⟨i,eq⟩ := List.mem_ofFn.mp rest
      subst R
      have entered : frameRoom (frame r N f.d i.val)∈(List.finRange 25).map (fun j=>frameRoom (frame r N f.d j.val)) :=
        List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
      have charged := entry_le_sum _ _ entered
      unfold room
      omega
  unfold frameRoom at le
  omega

theorem large (r : Rates) (positive : (0:ℝ)<r.base) :
    ∀ᶠ N : ℕ in atTop,∀ f : Public.Field N,f.S.height=height (degreeRate r.base) N →
      ∀ R,(mount r f).field.Active R → 16≤(mount r f).field.S.height*R.width := by
  have dp : 0<degreeRate r.base := by unfold degreeRate; positivity
  filter_upwards [(AuxiliaryFieldGeometry.heightTop (degreeRate r.base) dp).eventually_ge_atTop 16] with N h
  intro f heightEq R active
  change R∈first r N f.d::List.ofFn (fun i : Fin 25=>frame r N f.d i.val) at active
  have pos : 0<R.width := by
    rcases List.mem_cons.mp active with firstEq|other
    · subst R
      exact Nat.pow_pos (by decide)
    · obtain ⟨i,eq⟩ := List.mem_ofFn.mp other
      subst R
      exact Nat.pow_pos (by decide)
  change 16≤f.S.height*R.width
  rw [heightEq]
  exact h.trans (Nat.le_mul_of_pos_right _ pos)

theorem alphabet_rate {X : ℕ→Type} {d z : ℝ} (dp : 0<d) (zp : 0<z) :
    Rate (X:=X) z (fun N _=>alphabet d z N) := by
  refine ⟨zp.le,fun η hp=>?_⟩
  filter_upwards [(alphabetScale d z dp zp).eventually (Iio_mem_nhds (lt_add_of_pos_right z hp)),
    timeTop.eventually_gt_atTop 0] with N edge pos
  intro x
  have ap : (0:ℝ)<alphabet d z N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  apply (Real.log_le_log_iff ap (exp_pos _)).mp
  rw [Real.log_exp]
  exact ((div_lt_iff₀ pos).mp edge).le

private theorem sum_rate {X : ℕ→Type} {I : Type} (xs : List I) (f : I → BitYBackend.Cost X)
    (rates : ∀ i∈xs,Rate 0 (f i)) : Rate 0 (fun N x=>(xs.map (fun i=>f i N x)).sum) := by
  induction xs with
  | nil => exact Rate.c 0
  | cons i rest ih =>
    exact (rates i List.mem_cons_self).add (ih (fun j h=>rates j (List.mem_cons_of_mem _ h)))

theorem room_rate {X : ℕ→Type} (r : Rates) (rad : (r.rational:ℝ)=rationalCap)
    (lo : (95/100:ℝ)≤r.base) (hi : (r.base:ℝ)≤24/25)
    (ep : 0≤(r.reserve:ℝ)) (small : (r.reserve:ℝ)≤1/10000)
    (d : Cost X) (degreeEq : ∀ᶠ N : ℕ in atTop,∀ x,d N x=ActualFieldDegree.degree (degreeRate r.base) N) :
    Rate 0 (fun N x=>room r N (d N x)) := by
  have bp : 0<(r.base:ℝ) := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<degreeRate r.base := by unfold degreeRate; positivity
  have powBits (z : ℚ) (zp : 0<(z:ℝ)) : Rate 0 (fun N x=>(auxiliary r N (d N x) z).size) :=
    ((alphabet_rate (X:=X) dp zp).size).mono (degreeEq.mono fun N known x=>by
      rw [WideAuxHandoffCm.alphabet r (known x)])
  have range (i : ℕ) : r.base≤r.iter i :=
    (WideDirectReportGeometryCm.iter_range r rad lo hi ep small i).1
  have zpos (i : ℕ) : 0<(r.iter i:ℝ) := bp.trans_le (by exact_mod_cast range i)
  have cut (i : ℕ) : Rate 0 (fun N x=>(threshold r N (d N x) (r.iter i)).size) :=
    ((alphabet_rate (X:=X) (WideRetimedThresholdCm.positive r bp _) (zpos i)).size).mono
      (degreeEq.mono fun N known x=>by rw [WideRetimedThresholdCm.exact r (known x)])
  have inner (i : Fin 25) : Rate 0 (fun N x=>frameRoom (frame r N (d N x) i.val)) := by
    have wp : 0<(r.width (r.iter i.val):ℝ) := by rw [r.width_real]; unfold RetimedWideGeometryCm.innerWidth; linarith only [zpos i.val,bp,ep]
    exact ((powBits _ wp).add (cut i.val)).add (cut (i.val+1))
  have wp : 0<(r.sourceWidth:ℝ) := by
    rw [r.sourceWidth_real rad]
    unfold RetimedWideGeometryCm.sourceWidth
    have child := (RetimedWideGeometryCm.bounds lo hi ep small).2.2.2.2.2.1
    linarith only [child,bp,ep,show RetimedWideGeometryCm.sourceCap=1024 from rfl]
  have stock : Rate 0 (fun N (_ : X N)=> (rationalCutoff N).size) := by
    have computed := (RetimedMainFloorSharpRateCm.units_rate (X:=X) (b:=1024) (by norm_num)).size
    simpa only [WideDirectReportGeometryCm.stock_units] using computed
  have parent : Rate 0 (fun N x=>(first r N (d N x)).parent.size) := by
    apply stock.mono
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
    intro x
    simpa only [first_limit r (d N x) pos, WideDirectReportGeometryCm.stock_alphabet,
      RetimedWideGeometryCm.sourceCap] using
        (Nat.le_refl (alphabet (83/100) 1024 N).size)
  exact ((((powBits _ wp).add parent).add (cut 0)).add
    (sum_rate (List.finRange 25) (fun i N x=>frameRoom (frame r N (d N x) i.val))
      (fun i _=>inner i))).add stock

end WideDirectScheduleRateCm

#print axioms WideDirectScheduleRateCm.fits
#print axioms WideDirectScheduleRateCm.large
#print axioms WideDirectScheduleRateCm.room_rate
