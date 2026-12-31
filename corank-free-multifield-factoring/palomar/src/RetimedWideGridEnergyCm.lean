/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainNearGeometry.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import RetimedWideGridProbabilityCm
public import AuxiliaryClosePairs
import all AuxiliaryClosePairs

@[expose] public section

/-! The full rational close-pair moment at the retimed wide cutoff,
retaining every original field and slope label. -/
noncomputable section
namespace RetimedWideGridEnergyCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliaryFieldGeometry
open AuxiliaryTaggedPopulation AuxiliaryTaggedGrid AuxiliaryGridMoment RationalGridEnergy
open RetimedWideGeometryCm (degreeRate rationalCap)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 7600000
set_option maxRecDepth 18500

private theorem square {q p y j M V : ℕ} [NeZero q] {C : ℝ}
    (jp : 0<j) (env : 0<envSize M)
    (caps : ∀Q∈fieldPrimes M,∀t∈labels q M Q,∀i∈range j,∀k∈range j,
      cellSize q p y j M V Q i k t≤2097153*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2+error C q p y j M V Q i k t)
    (energy : avg q M (fun Q t=>∑i∈range j,∑k∈range j,(error C q p y j M V Q i k t)^2)≤
      (AuxiliaryTaggedPopulation.reference q p y M V)^2/(j:ℝ)^2) :
    avg q M (fun Q t=>∑i∈range j,∑k∈range j,(cellSize q p y j M V Q i k t)^2)≤
      (2*(2097153:ℝ)^2+2)*(AuxiliaryTaggedPopulation.reference q p y M V)^2/(j:ℝ)^2 := by
  let m := AuxiliaryTaggedPopulation.reference q p y M V
  let x := 2097153*m/(j:ℝ)^2
  let E := fun Q t=>∑i∈range j,∑k∈range j,(error C q p y j M V Q i k t)^2
  let K := 2*(2097153:ℝ)^2*m^2/(j:ℝ)^2
  have jr : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have hm := avgMono (q:=q) (M:=M)
    (f:=fun Q t=>∑i∈range j,∑k∈range j,(cellSize q p y j M V Q i k t)^2)
    (g:=fun Q t=>K+2*E Q t) (by
      intro Q hQ t ht
      have per (i k : ℕ) (hi : i∈range j) (hk : k∈range j) :
          (cellSize q p y j M V Q i k t)^2≤2*x^2+2*(error C q p y j M V Q i k t)^2 := by
        let e := error C q p y j M V Q i k t
        have h : cellSize q p y j M V Q i k t≤x+e := caps Q hQ t ht i hi k hk
        have w := pow_le_pow_left₀ (Nat.cast_nonneg _ : 0≤cellSize q p y j M V Q i k t) h 2
        change (cellSize q p y j M V Q i k t)^2≤(x+e)^2 at w
        change (cellSize q p y j M V Q i k t)^2≤2*x^2+2*e^2
        nlinarith only [w,sq_nonneg (x-e)]
      apply (sum_le_sum (s:=range j) (fun i hi=>sum_le_sum (s:=range j) (fun k hk=>per i k hi hk))).trans_eq
      simp only [E,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
      dsimp only [K,x]
      field_simp [jr.ne'])
  rw [avgAdd,avgScale] at hm
  have c := avgConst (q:=q) (c:=K) (by dsimp only [K];positivity) env
  apply hm.trans ((add_le_add c (mul_le_mul_of_nonneg_left energy (by norm_num : (0:ℝ)≤2))).trans_eq ?_)
  dsimp only [K,m]
  ring

theorem grid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {β W δr T : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (wp : 0<W) (dr : 0<δr) (tp : 0<T) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, ∀ _inst : NeZero q,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let m := AuxiliaryTaggedPopulation.reference q p y M V
      0<p → p.Coprime q → p≤alphabet δr T N → q≤alphabet δr T N →
      (q=1 ∨ q.Prime ∧ (1/2:ℝ)*H N≤log (q:ℝ)) →
      exp ((1/2:ℝ)*H N)≤ m →
      avg q M (fun Q t=>∑i∈range (mesh N),∑k∈range (mesh N),
        (cellSize q p y (mesh N) M V Q i k t)^2)≤
        (2*(2097153:ℝ)^2+2)*m^2/(mesh N:ℝ)^2 := by
  obtain ⟨C,C0,integrate⟩ := AuxiliaryTaggedGrid.integrated grh
  let d := degreeRate β
  have dp : 0<d := by unfold d degreeRate; positivity
  have ap : 0<rationalCap := by norm_num [rationalCap]
  let ht := heightTop d dp
  have changeM := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp
    (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [LateAuxiliaryWeightedSieve.overhead d W 1 (1/8) dp wp (by norm_num) (by norm_num),
    ht.eventually_ge_atTop 32,ht.eventually priceSmall,changeM.eventually_ge_atTop (8*C),
    alphabetPower d δr T (1/8) dp dr tp (by norm_num),
    alphabetPower d d W (1/8) dp dp wp (by norm_num),
    LateAuxiliaryWeightedSieve.space d d W dp dp wp,
    LateAuxiliaryWeightedSieve.space d δr T dp dr tp,
    LateAuxiliaryWeightedSieve.space d d rationalCap dp dp ap,
    RetimedWideGridCellsCm.numerators rh lo hi wp dr tp,
    RetimedWideGridCellsCm.denominators rh d W dp wp,
    MainInternalRationalCells.meshLog (show (0:ℝ)<1/16 by norm_num),meshRanges,timeTop.eventually_gt_atTop 0] with
    N overhead M32 Mprice cs qs vs Vc cap ac An Bn meshL meshInfo Hn
  intro q p inst d' M V y m pp pc pcap qcap cond room
  let J := mesh N
  have jp : 0<J := (by decide : 0<2).trans_le meshInfo.1
  have jr : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have j2 := pow_pos jr 2
  have sh := max_le (max_le (pcap.trans cap.2) (qcap.trans cap.2)) (max_le ac.2 Vc.2)
  have e : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  have js : (J:ℝ)^2≤exp ((1/8:ℝ)*H N) := by
    apply (log_le_log_iff j2 (exp_pos _)).mp
    rw [log_pow,log_exp]
    change log (J:ℝ)≤(1/16:ℝ)*H N at meshL
    norm_num only [Nat.cast_ofNat]
    linarith only [meshL]
  have proj : (J:ℝ)^2≤ m :=
    js.trans ((exp_le_exp.mpr (by linarith only [Hn])).trans room)
  have kind := cond.imp_right And.left
  have loM : 0<3*M/4 := by
    have hp : 32≤M := M32
    omega
  have energy := AuxiliaryGridMoment.normalized loM e
    (integrate q p y J M V jp (Nat.pow_pos (by decide)) ((by decide : 0<32).trans_le M32) pp kind pc sh)
  apply square (C:=C) jp e
  · intro Q hQ t _ i _ k _
    have v0 : 0<V := Nat.pow_pos (by decide)
    have allowed := AuxiliaryFieldAllowance.finite (p:=p) C0 M32 (NeZero.pos q) v0 hQ cs
      ((Nat.cast_le.mpr qcap).trans qs) vs
    exact RetimedWideGridProbabilityCm.cellUpper kind M32 hQ C0 (An q p pp pcap cond i) (Bn q p k)
      ((one_le_div j2).mpr proj) allowed t
  · let L := 4224*log (M:ℝ)*((tops M V p*V).size:ℝ)
    have paid : price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤L*m :=
      AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh (NeZero.pos q) M32 Mprice Vc.1
    have o := overhead p
    rw [one_mul] at o
    have m0 : 0≤ m := (exp_pos _).le.trans room
    have grow : L*(J:ℝ)^2≤exp ((1/4:ℝ)*H N) :=
      (mul_le_mul o js j2.le (exp_pos _).le).trans_eq (by rw [←exp_add]; congr 1; ring)
    have charge : L*(J:ℝ)^2≤ m := grow.trans ((exp_le_exp.mpr (by linarith only [Hn])).trans room)
    apply energy.trans (paid.trans ((le_div_iff₀ j2).mpr ?_))
    calc
      _ = (L*(J:ℝ)^2)*m := by ring
      _ ≤ m*m := mul_le_mul_of_nonneg_right charge m0
      _ = m^2 := by ring

theorem close (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {β W δr T : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (wp : 0<W) (dr : 0<δr) (tp : 0<T) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, ∀ _inst : NeZero q,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let m := AuxiliaryTaggedPopulation.reference q p y M V
      0<p → p.Coprime q → p≤alphabet δr T N → q≤alphabet δr T N →
      (q=1 ∨ q.Prime ∧ (1/2:ℝ)*H N≤log (q:ℝ)) →
      exp ((1/2:ℝ)*H N)≤ m →
      avg q M (AuxiliaryClosePairs.count N q p y M V)≤
        13*(2*(2097153:ℝ)^2+2)*m^2/(mesh N:ℝ) := by
  filter_upwards [grid rh grh lo hi wp dr tp,meshRanges] with N cells meshInfo
  intro q p inst d M V y m pp pc pcap qcap cond room
  let j := mesh N
  have jp : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have jr : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  let F := fun Q t=>∑i∈range j,∑k∈range j,(AuxiliaryGridMoment.cellSize q p y j M V Q i k t)^2
  have a := avgMono (q:=q) (M:=M) (f:=AuxiliaryClosePairs.count N q p y M V)
    (g:=fun Q t=>13*(j:ℝ)*F Q t)
    (fun Q hQ t ht=>AuxiliaryClosePairs.physical pp hQ t (mem_product.mp (mem_filter.mp ht).1).1
      (Nat.pow_pos (by decide)) jp)
  rw [avgScale] at a
  apply a.trans ((mul_le_mul_of_nonneg_left (cells q p inst pp pc pcap qcap cond room)
    (show (0:ℝ)≤13*(j:ℝ) by positivity)).trans_eq ?_)
  change 13*(j:ℝ)*((2*(2097153:ℝ)^2+2)*m^2/(j:ℝ)^2)=13*(2*(2097153:ℝ)^2+2)*m^2/(j:ℝ)
  field_simp [jr.ne']

end RetimedWideGridEnergyCm

#print axioms RetimedWideGridEnergyCm.grid
#print axioms RetimedWideGridEnergyCm.close
