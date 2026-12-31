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

public import RetimedWideGridCellsCm
public import AuxiliaryRationalGridException
import all AuxiliaryRationalGridException

@[expose] public section

/-! The actual retimed wide rational grid has uniformly bounded
cell sizes off an averaged exponentially small exceptional set. -/
noncomputable section
namespace RetimedWideGridProbabilityCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliaryFieldGeometry
open AuxiliaryTaggedPopulation AuxiliaryTaggedGrid AuxiliaryGridMoment RationalGridEnergy
open RetimedWideGeometryCm (degreeRate rationalCap)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 7500000
set_option maxRecDepth 18000

theorem cellUpper {q p y j M V Q i k : ℕ} [NeZero q] {C : ℝ}
    (kind : q=1 ∨ q.Prime) (mp : 32≤M) (hQ : Q∈fieldPrimes M) (C0 : 0≤C)
    (A : ((cell (tagNumerators q y M V p) (numeratorBin j M V p) i).card:ℝ)≤
       4096*(tagNumerators q y M V p).card/(j:ℝ))
    (B : ((cell (keptDen V q p) (denominatorBin j V) k).card:ℝ)≤128*(keptDen V q p).card/(j:ℝ))
    (room : 1≤AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2)
    (allow : OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1) (keptDen V q p)≤1)
    (t : ℕ×ZMod q) :
    cellSize q p y j M V Q i k t≤2097153*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2+
      error C q p y j M V Q i k t := by
  let S := cell (tagNumerators q y M V p) (numeratorBin j M V p) i
  let T := cell (keptDen V q p) (denominatorBin j V) k
  let c := OriginalSmoothRationalGrid.reference Q q S T
  let z := OriginalSmoothRationalGrid.allowance C Q q (upper j p M V i) (V+1) T
  let n := cellSize q p y j M V Q i k t
  let m := AuxiliaryTaggedPopulation.reference q p y M V
  have pc := (principal kind mp hQ S T).2
  have ab := mul_le_mul A B (Nat.cast_nonneg _) (show 0≤4096*((tagNumerators q y M V p).card:ℝ)/(j:ℝ) by positivity)
  have upperC : c≤2097152*m/(j:ℝ)^2 := by
    refine pc.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ab (by positivity : (0:ℝ)≤q*(M:ℝ))) (by norm_num : (0:ℝ)≤4)).trans_eq ?_)
    dsimp only [m,AuxiliaryTaggedPopulation.reference]
    ring
  have za : z≤1 := (AuxiliaryGridMoment.allowanceMono (j:=j) (i:=i) (k:=k) C0).trans allow
  have e : |n-c|-z≤error C q p y j M V Q i k t := le_max_left _ _
  change 1≤ m/(j:ℝ)^2 at room
  change n≤2097153*m/(j:ℝ)^2+error C q p y j M V Q i k t
  calc
    n ≤ c+z+error C q p y j M V Q i k t := by linarith only [e,le_abs_self (n-c)]
    _ ≤ (2097152*m/(j:ℝ)^2+m/(j:ℝ)^2)+_ := add_le_add_left (add_le_add upperC (za.trans room)) _
    _ = _ := by ring


def bad {q : ℕ} (p y j M V Q : ℕ) (t : ℕ×ZMod q) : ℝ :=
  if ∃i∈range j,∃k∈range j,
    2097154*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2 < cellSize q p y j M V Q i k t then 1 else 0

theorem finite {q p y j M V : ℕ} [NeZero q] {C fee : ℝ} (jp : 0<j)
    (mp : 0<AuxiliaryTaggedPopulation.reference q p y M V)
    (caps : ∀Q∈fieldPrimes M,∀t∈AuxiliaryTaggedEnergy.labels q M Q,∀i∈range j,∀k∈range j,
      cellSize q p y j M V Q i k t≤2097153*AuxiliaryTaggedPopulation.reference q p y M V/(j:ℝ)^2+
        AuxiliaryTaggedGrid.error C q p y j M V Q i k t)
    (energy : avg q M (fun Q t=>∑i∈range j,∑k∈range j,(AuxiliaryTaggedGrid.error C q p y j M V Q i k t)^2)≤
      fee*(AuxiliaryTaggedPopulation.reference q p y M V)^2/(j:ℝ)^4) :
    avg q M (bad (q:=q) p y j M V)≤fee := by
  let m:=AuxiliaryTaggedPopulation.reference q p y M V
  let v:=m/(j:ℝ)^2
  have jr : 0<(j:ℝ):=Nat.cast_pos.mpr jp
  have vp : 0<v:=div_pos mp (sq_pos_of_pos jr)
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈AuxiliaryTaggedEnergy.labels q M Q) :
      v^2*bad p y j M V Q t≤∑i∈range j,∑k∈range j,(AuxiliaryTaggedGrid.error C q p y j M V Q i k t)^2 := by
    unfold bad
    split
    next h =>
      obtain ⟨i,hi,k,hk,raised⟩:=h
      let E:=AuxiliaryTaggedGrid.error C q p y j M V Q
      have b:=caps Q hQ t ht i hi k hk
      have ee : v≤E i k t := by
        change 2097154*m/(j:ℝ)^2<_ at raised
        change _≤2097153*m/(j:ℝ)^2+E i k t at b
        rw [mul_div_assoc] at b raised
        change 2097154*v<_ at raised
        change _≤2097153*v+E i k t at b
        linarith only [b,raised]
      have one:=Finset.single_le_sum (s:=range j) (f:=fun u=>(E i u t)^2) (fun u _=>sq_nonneg _) hk
      have two:=Finset.single_le_sum (s:=range j) (f:=fun u=>∑w∈range j,(E u w t)^2)
        (fun u _=>sum_nonneg (fun _ _=>sq_nonneg _)) hi
      rw [mul_one]
      exact (pow_le_pow_left₀ vp.le ee 2).trans (one.trans two)
    next _ =>
      rw [mul_zero]
      exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _))
  have b:=(avgMono per).trans energy
  rw [avgScale] at b
  apply le_of_mul_le_mul_left (a:=v^2) _ (sq_pos_of_pos vp)
  exact b.trans_eq (by dsimp only [v,m];ring)


theorem grid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {β W δr T : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (wp : 0<W) (dr : 0<δr) (tp : 0<T) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, ∀ _inst : NeZero q,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      0<p → p.Coprime q → p≤alphabet δr T N → q≤alphabet δr T N →
      (q=1 ∨ q.Prime ∧ (1/2:ℝ)*H N≤log (q:ℝ)) →
      exp ((1/2:ℝ)*H N)≤AuxiliaryTaggedPopulation.reference q p y M V →
      avg q M (bad (q:=q) p y (mesh N) M V)≤exp (-(1/8:ℝ)*H N) := by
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
  intro q p inst d' M V y pp pc pcap qcap cond room
  let m := AuxiliaryTaggedPopulation.reference q p y M V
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
  apply finite (C:=C) jp ((exp_pos _).trans_le room)
  · intro Q hQ t _ i _ k _
    have v0 : 0<V := Nat.pow_pos (by decide)
    have allowed := AuxiliaryFieldAllowance.finite (p:=p) C0 M32 (NeZero.pos q) v0 hQ cs
      ((Nat.cast_le.mpr qcap).trans qs) vs
    exact cellUpper kind M32 hQ C0 (An q p pp pcap cond i) (Bn q p k)
      ((one_le_div j2).mpr proj) allowed t
  · let L := 4224*log (M:ℝ)*((tops M V p*V).size:ℝ)
    have paid : price q p y M V/(((3*M/4:ℕ):ℝ)*envSize M*q)≤L*m :=
      AuxiliaryTaggedBudget.finite (p:=p) (y:=y) rh (NeZero.pos q) M32 Mprice Vc.1
    have o := overhead p
    rw [one_mul] at o
    have m0 : 0≤ m := (exp_pos _).le.trans room
    have j4 : (J:ℝ)^4≤exp ((1/4:ℝ)*H N) := calc
      _ = ((J:ℝ)^2)^2 := by ring
      _ ≤ (exp ((1/8:ℝ)*H N))^2 := pow_le_pow_left₀ (sq_nonneg _) js 2
      _ = _ := by rw [pow_two,←exp_add]; congr 1; ring
    have grow : L*(J:ℝ)^4≤exp ((3/8:ℝ)*H N) :=
      (mul_le_mul o j4 (by positivity) (exp_pos _).le).trans_eq (by rw [←exp_add]; congr 1; ring)
    have pay : exp ((3/8:ℝ)*H N)≤exp (-(1/8:ℝ)*H N)*m := calc
      _ = exp (-(1/8:ℝ)*H N)*exp ((1/2:ℝ)*H N) := by rw [←exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left room (exp_pos _).le
    apply energy.trans (paid.trans ((le_div_iff₀ (pow_pos jr 4)).mpr ?_))
    calc
      _ = (L*(J:ℝ)^4)*m := by ring
      _ ≤ (exp (-(1/8:ℝ)*H N)*m)*m := mul_le_mul_of_nonneg_right (grow.trans pay) m0
      _ = _ := by change _=exp (-(1/8:ℝ)*H N)*m^2; ring

end RetimedWideGridProbabilityCm

#print axioms RetimedWideGridProbabilityCm.grid
