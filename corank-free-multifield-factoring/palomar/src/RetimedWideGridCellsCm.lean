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

public import LateAuxiliaryRationalCells
public import RetimedWideGeometryCm
import all LateAuxiliaryRationalCells

@[expose] public section

/-! Uniform cell population bounds for the actual retimed rational
carrier. Prime tag deletion is paid even when the tag lies below
the rational smoothness cutoff. -/
noncomputable section
namespace RetimedWideGridCellsCm

open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryTaggedPopulation RationalGridEnergy
open RetimedWideGeometryCm (degreeRate rationalCap)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 6600000
set_option maxRecDepth 18500

theorem numerators (rh : RiemannHypothesis) {β E δr R : ℝ}
    (lo : 95/100≤β) (hi : β≤24/25) (ep : 0<E) (dr : 0<δr) (rp : 0<R) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, 0<p → p≤alphabet δr R N →
      (q=1 ∨ q.Prime ∧ (1/2:ℝ)*H N≤log (q:ℝ)) → ∀ i : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d E N
      let y := alphabet d rationalCap N
      ((cell (tagNumerators q y M V p) (numeratorBin (mesh N) M V p) i).card:ℝ)≤
        4096*(tagNumerators q y M V p).card/(mesh N:ℝ) := by
  let d := degreeRate β
  let A := rationalCap
  let lower := AuxiliaryRationalNumerators.lower d E (R+1)
  let upper := AuxiliaryRationalNumerators.upper d E
  let ex := bits d A
  have dL : (57/40:ℝ)≤d := by dsimp [d,degreeRate]; linarith only [lo]
  have dU : d≤(36/25:ℝ) := by dsimp [d,degreeRate]; linarith only [hi]
  have dp : 0<d := (by norm_num : (0:ℝ)<57/40).trans_le dL
  have ap : 0<A := by norm_num [A,rationalCap]
  have aL : (1:ℝ)≤A := by norm_num [A,rationalCap]
  have aU : A≤2 := by norm_num [A,rationalCap]
  have adp := mul_pos dp ap
  have adL : (57/40:ℝ)≤d*A := by
    simpa only [mul_one] using mul_le_mul dL aL (by norm_num : (0:ℝ)≤1) dp.le
  have adU : d*A≤3 := (mul_le_mul dU aU ap.le (by norm_num)).trans (by norm_num)
  have bound : 1/4096≤1/d/A/2 ∧ 1/d/A+1/10≤(1:ℝ) := by
    rw [show 1/d/A=1/(d*A) by rw [div_div]]
    constructor
    · have h : (1/2048:ℝ)≤1/(d*A) := (le_div_iff₀ adp).mpr (by linarith only [adU])
      linarith only [h]
    · have h := (div_le_iff₀ adp).mpr (show (1:ℝ)≤(9/10)*(d*A) by linarith only [adL])
      linarith only [h]
  have sUpper : 1/d/(3*A)+1/1000≤(1/4:ℝ) := by
    have z : 1/d/(3*A)≤(249/1000:ℝ) := by
      rw [div_div]
      apply (div_le_iff₀ (mul_pos dp (mul_pos (by norm_num) ap))).mpr
      nlinarith only [adL]
    linarith only [z]
  have scales := AuxiliaryRationalNumerators.scales d E (R+1) dp ep
  obtain ⟨threshold,whole⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  have axes := AuxiliaryUniformDensity.axesBoth (1/d) A (1/10) threshold (one_div_pos.mpr dp) ap
    (by norm_num) lower upper ex scales.1 scales.2 (alphabetScale d A dp ap)
  filter_upwards [axes,AuxiliaryRationalNumerators.endpoint d E (R+1) dp ep,
    AuxiliaryRationalNumerators.actual rh d E d A δr R (1/1000) dp ep dp ap dr rp (by norm_num),
    AuxiliaryPointDensity.cap δr R dr rp,meshRanges,scaleTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (4*log 16),timeTop.eventually_gt_atTop 0] with
    N axes endpoints rational pLog meshInfo rootPos room Hpos
  intro q p pp pcap kind i d' M V y
  let j := mesh N
  let z := tops M V p
  let A0 := FifthOwnRationalPopulation.nums y M V p
  let A1 := tagNumerators q y M V p
  have n := endpoints p pp (pLog p pp pcap)
  obtain ⟨low,eb,u0,high,uY,Yu,id⟩ := axes (z:ℝ) (Nat.cast_pos.mpr n.1) n.2.1 n.2.2
  let u := AuxiliaryUniformDensity.index ex N (z:ℝ)
  change 1/d/A/2*rootScale N≤u at low
  have lowerIndex : rootScale N≤4096*u := by
    have h := (mul_le_mul_of_nonneg_right bound.1 rootPos.le).trans low
    linarith only [h]
  have range := meshInfo.2.2 u lowerIndex
    (high.trans ((mul_le_mul_of_nonneg_right bound.2 rootPos.le).trans_eq (one_mul _)))
  have density := whole u u0 _ _ _ _ _ eb meshInfo.1 pp n.1 uY Yu id range.1 range.2 i
  have count : (A0.card:ℝ) ≤ 2*A1.card := by
    rcases kind with rfl|⟨pr,qH⟩
    · change (A0.card:ℝ)≤2*A0.card
      linarith only [(Nat.cast_nonneg A0.card : (0:ℝ)≤_)]
    · have drop := AuxiliaryTaggedPopulation.eraseTag q p y M V pr
      have cut : ((A0.card:ℕ):ℝ)≤A1.card+(z/q:ℕ) := by exact_mod_cast drop
      have raw := (rational p pp pcap).2
      have huge : 16*exp ((1/d/(3*A)+1/1000)*H N)≤(q:ℝ) := by
        apply (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) (Nat.cast_pos.mpr pr.pos)).mp
        rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
        have cap := mul_le_mul_of_nonneg_right sUpper Hpos.le
        linarith only [cap,qH,room]
      have reserve : ((z/q:ℕ):ℝ)≤(z:ℝ)*exp (-((1/d/(3*A)+1/1000)*H N))/16 := calc
        _ ≤ (z:ℝ)/q := Nat.cast_div_le
        _ ≤ (z:ℝ)/(16*exp ((1/d/(3*A)+1/1000)*H N)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) (exp_pos _)) huge
        _ = _ := by rw [exp_neg]; ring
      change (z:ℝ)*exp (-((1/d/(3*A)+1/1000)*H N))/8≤(A0.card:ℝ) at raw
      linarith only [raw,reserve,cut]
  have sub : cell A1 (numeratorBin j M V p) i⊆cell A0 (numeratorBin j M V p) i := by
    intro k hk
    obtain ⟨mem,bin⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨?_,bin⟩
    change k∈tagNumerators q y M V p at mem
    change k∈tagNumerators 1 y M V p
    unfold tagNumerators SmoothDenominatorMarginal.numerators at mem ⊢
    obtain ⟨interval,smooth,_⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨interval,smooth,Nat.coprime_one_right k⟩
  have factor : 2048*(A0.card:ℝ)≤4096*A1.card := by linarith only [count]
  exact (Nat.cast_le.mpr (card_le_card sub)).trans
    (density.trans (div_le_div_of_nonneg_right factor (Nat.cast_nonneg j)))

theorem denominators (rh : RiemannHypothesis) (d E : ℝ) (dp : 0<d) (ep : 0<E) :
    ∀ᶠ N : ℕ in atTop,∀q p k : ℕ,
    let V := alphabet d E N
    ((cell (keptDen V q p) (denominatorBin (mesh N) V) k).card:ℝ)≤
      128*(keptDen V q p).card/(mesh N:ℝ) := by
  have vtop := AuxiliaryRationalReference.alphTop d E dp ep
  have nt : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have grow := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp (nt.comp vtop))
  filter_upwards [vtop.eventually_ge_atTop 32,vtop.eventually primePriceSmall,vtop.eventually (den rh),
    (alphabetScale d E dp ep).eventually (lt_mem_nhds (half_lt_self ep)),
    MainInternalRationalCells.meshLog (show 0<E/32 by positivity),meshRanges,
    timeTop.eventually_ge_atTop (32*log 32/E),timeTop.eventually_gt_atTop 0,
    grow.eventually_ge_atTop 64] with N v32 cost supply vlow meshL meshInfo room hp many
  intro q p k V
  let j := mesh N
  have j0 : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have jp : 0<(j:ℝ) := Nat.cast_pos.mpr j0
  have v1 : 1<(V:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have vp := zero_lt_one.trans v1
  have logCap : 32*(j:ℝ)≤(V:ℝ)^(1/4:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) jp) (rpow_pos_of_pos vp _)).mp
    rw [log_mul (by norm_num : (32:ℝ)≠0) jp.ne',log_rpow vp]
    have rm := (div_le_iff₀ ep).mp room
    have low := (lt_div_iff₀ hp).mp vlow
    change log (j:ℝ)≤E/32*H N at meshL
    change E/2*H N<log (V:ℝ) at low
    change 32*log 32≤H N*E at rm
    have log32 : log 32≤E*H N/32 := (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr (by
      rw [mul_comm E,mul_comm (log 32)]; exact rm)
    calc
      _ ≤ E*H N/32+E/32*H N := add_le_add log32 meshL
      _ ≤ (1/4:ℝ)*(E/2*H N) := by nlinarith only [mul_nonneg ep.le hp.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left low.le (by norm_num)
  have jv : j≤V := Nat.cast_le.mp (show (j:ℝ)≤V by
    have x := logCap.trans ((rpow_le_rpow_of_exponent_le v1.le (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one _))
    linarith only [x,jp])
  have paid : primePrice V≤(V:ℝ)/(32*(j:ℝ)) := by
    apply cost.trans ((le_div_iff₀ (mul_pos (by norm_num) jp)).mpr ?_)
    have b := mul_le_mul_of_nonneg_left logCap (rpow_nonneg vp.le (3/4:ℝ))
    rw [←rpow_add vp] at b
    norm_num at b
    exact b
  have high := denominatorCell rh j0 jv v32 paid k
  have sub : cell (keptDen V q p) (denominatorBin j V) k⊆cell (dens V) (denominatorBin j V) k := by
    intro b hb
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hb).1),(mem_filter.mp hb).2⟩
  have lost (t : ℕ) (s : Finset ℕ) : s.card≤(s.erase t).card+1 := by
    by_cases h:t∈s
    · rw [card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega
  have h1 := lost q (dens V)
  have h2 := lost p ((dens V).erase q)
  have total : (dens V).card≤2*(keptDen V q p).card := by
    change 64≤exp (log (V:ℝ))/(log (V:ℝ))^1 at many
    rw [exp_log vp,pow_one] at many
    have m := (le_div_iff₀ (log_pos v1)).mp many
    have two : (2:ℝ)≤(V:ℝ)/(32*log (V:ℝ)) := (le_div_iff₀ (mul_pos (by norm_num) (log_pos v1))).mpr (by linarith only [m])
    have b : 2≤(keptDen V q p).card := by exact_mod_cast two.trans (supply q p)
    unfold keptDen at b ⊢
    omega
  have factor : 64*((dens V).card:ℝ)≤128*(keptDen V q p).card := by
    have z : ((dens V).card:ℝ)≤2*(keptDen V q p).card := by exact_mod_cast total
    linarith only [z]
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (high.trans (div_le_div_of_nonneg_right factor jp.le))


end RetimedWideGridCellsCm

#print axioms RetimedWideGridCellsCm.numerators
#print axioms RetimedWideGridCellsCm.denominators
