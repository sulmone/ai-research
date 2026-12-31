/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPositivePlane
public import AuxiliaryCroppedDensity
public import AuxiliaryFieldGeometry
public import AuxiliaryOuterReferences
import all AuxiliaryCroppedDensity
import all AuxiliaryFieldGeometry
import all AuxiliaryOuterReferences

@[expose] public section

noncomputable section
namespace Wave3GOrdinaryProfile

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop rootIdentity floorExpLog)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint ActualFieldDegree
open OriginalMainCalibration AuxiliaryOuterReferences
open PhysicalPointTest (ref)
open scoped Topology Classical

/-- Ordinary source or divided bulk axis. The parent is tested via the
root and exact division on the selected point, so this profile has no
octave test. -/
def profile (κ W a cap : ℝ) : PhysicalPairedVolume.Profile where
  degree := degree κ
  noise := noise
  width := alphabet κ W
  height := height κ
  rootCap := alphabet κ cap
  parent := fun _ => 0
  child := bits κ a

theorem latticeScales {κ W a cap : ℝ} (κ0 : 0<κ) (κ2 : κ<2)
    (W0 : 0<W) (a0 : (1/2:ℝ)<a) :
    Wave3GPositivePlane.PositiveProfile (profile κ W a cap) := by
  refine ⟨PhysicalAuxiliaryLatticeTail.actual κ W κ0 κ2 W0, ?_⟩
  have al := alphabetScale κ a κ0 (by linarith only [a0])
  have deg := (ActualFieldDegree.scale κ0).1.eventually (gt_mem_nhds κ2)
  filter_upwards [al.eventually (lt_mem_nhds a0), deg, timeTop.eventually_gt_atTop 0,
    scaleTop.eventually_gt_atTop 0] with N y d H0 r0
  refine ⟨((lt_div_iff₀ H0).mp y).le, ?_, ?_⟩
  · exact Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1)
  · have d' : (degree κ N : ℝ)/rootScale N<2 := d
    have h : (degree κ N : ℝ)<2*rootScale N := (div_lt_iff₀ r0).mp d'
    exact h.le.trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤2048) r0.le)

private theorem logHeight {κ W : ℝ} (κ0 : 0<κ) (W0 : 0<W) :
    Tendsto (fun N : ℕ => log ((height κ N:ℝ)*(alphabet κ W N:ℝ))/workScale N)
      atTop (𝓝 (1/κ)) := by
  have s := (heightScale κ κ0).add (AuxiliaryCroppedDensity.cutoffWork κ W κ0 W0)
  rw [add_zero] at s
  apply s.congr'
  filter_upwards [(AuxiliaryFieldGeometry.heightTop κ κ0).eventually_gt_atTop 0] with N hm
  rw [←add_div, log_mul (Nat.cast_pos.mpr hm).ne'
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<(2:ℕ))) : 0<(alphabet κ W N:ℝ)).ne']

/-- The positive central-row inputs at genuine rounded schedule
scales. The old printed cutoff floor is absent. -/
theorem rowBounds (rh : RiemannHypothesis) {κ W a cap : ℝ}
    (κ0 : 0<κ) (κ2 : κ<2) (W0 : 0<W) (a0 : (1/2:ℝ)<a) (a1 : a≤1)
    (cap0 : 0<cap) (box : W<2*a) (loss : 1/κ+κ*W<3*a) :
    PhysicalPairedPositive.Bounds (profile κ W a cap) := by
  let α := 1/κ+κ*W
  have α0 : 0<α := add_pos (one_div_pos.mpr κ0) (mul_pos κ0 W0)
  have aPos : 0<a := by linarith only [a0]
  have Ylim := alphabetScale κ a κ0 aPos
  have Vlim := alphabetScale κ W κ0 W0
  let Y (N : ℕ) := levelY (bits κ a N)
  let V := alphabet κ W
  let r := rootScale
  let M := height κ
  have twoV := (Vlim.sub (Ylim.const_mul 2)).eventually (gt_mem_nhds
    (show W - 2*a < 0 by linarith only [box]))
  have aLt : a/10 < α := by
    have h := (lt_div_iff₀ κ0).mpr (by nlinarith only [κ2] : (1/2:ℝ)*κ < 1)
    dsimp only [α]
    linarith only [a1, h, mul_pos κ0 W0]
  let low (N : ℕ) := center κ W N - cost κ (cap+1) N - log 2
  let high (N : ℕ) := center κ W N + cost κ (cap+1) N
  have l0 := (workTop.inv_tendsto_atTop.const_mul (log 2))
  simp only [mul_zero] at l0
  have lo : Tendsto (fun N => low N/workScale N) atTop (𝓝 α) := by
    have s := ((centerScale κ W κ0 W0).sub (costScale κ (cap+1) κ0)).sub l0
    simp only [sub_zero] at s
    exact s.congr fun N => by simp [low, sub_div]; ring
  have hi : Tendsto (fun N => high N/workScale N) atTop (𝓝 α) := by
    have s := (centerScale κ W κ0 W0).add (costScale κ (cap+1) κ0)
    simp only [add_zero] at s
    exact s.congr fun N => by simp [high, add_div]
  have lower := (lo.sub (Ylim.const_mul (1/10))).eventually
    (lt_mem_nhds (show 0<α-(1/10)*a by linarith only [aLt]))
  have upper := (hi.sub (Ylim.const_mul 3)).eventually
    (gt_mem_nhds (show α-3*a<0 by linarith only [loss]))
  have Yhalf₀ := Ylim.mul timeFraction
  rw [mul_zero] at Yhalf₀
  have Yhalf := Yhalf₀.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have MH := (logHeight κ0 W0).eventually (gt_mem_nhds
    (show 1/κ<1/κ+1 by linarith))
  have capLim := (alphabetScale κ cap κ0 cap0).eventually (gt_mem_nhds (show cap<cap+1 by linarith))
  have yLB := Ylim.eventually (lt_mem_nhds a0)
  let eps := (1-α/(3*a))/2
  have epsPos : 0<eps := half_pos (sub_pos.mpr ((div_lt_iff₀ (by positivity : 0<3*a)).mpr (by linarith only [loss])))
  have density := AuxiliaryCroppedDensity.endpointDensity rh κ W κ a (cap+1) 0 eps
    κ0 W0 κ0 aPos (by norm_num) epsPos
  constructor
  · intro T ω P₀ ω0
    filter_upwards [Wave3GPositiveRows.capFromIndices T ω P₀ ω0, density, lower, upper, Yhalf,
      twoV, MH, capLim, yLB, timeTop.eventually_ge_atTop 100, scaleTop.eventually_gt_atTop (1/κ+2),
      workTop.eventually_gt_atTop 1, scaleTop.eventually_ge_atTop 10, geometry, eventually_gt_atTop (0:ℕ),
      (AuxiliaryFieldGeometry.heightTop κ κ0).eventually_gt_atTop 0,
      lo.eventually (lt_mem_nhds (half_lt_self α0)), workTop.eventually_ge_atTop (100/α)]
      with N pay den hLo hHi half vCap mCap qCap yLo H100 root W1 rTen geo pos Mp lBig huge
    intro q h b K len t G o qp qc hp hL hU bL bU t0 t1 Kp KV Gp Y' X γ ds glog long
    have H0 : 0<H N := by linarith only [H100]
    have Wp : 0<workScale N := zero_lt_one.trans W1
    have R0 : 0<rootScale N := by linarith only [root,one_div_pos.mpr κ0]
    have yLow : (1/2:ℝ)*H N≤Y N := ((lt_div_iff₀ H0).mp yLo).le
    have yp : 0<Y N := (mul_pos (by norm_num : (0:ℝ)<1/2) H0).trans_le yLow
    have yOne : 1≤Y N := by linarith only [yLow,H100]
    have yHigh : 2*Y N≤workScale N := by
      change (Y N/H N)*(H N/workScale N)<1/2 at half
      have c : Y N/workScale N=(Y N/H N)*(H N/workScale N) := by field_simp [H0.ne',Wp.ne']
      rw [←c] at half
      linarith only [(div_lt_iff₀ Wp).mp half]
    have qr : log (q:ℝ)≤(cap+1)*H N :=
      (log_le_log (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr qc)).trans ((div_lt_iff₀ H0).mp qCap).le
    have hUL : (h:ℝ)≤(M N:ℝ)*(V N:ℝ) := by exact_mod_cast hU
    have pCost : log ((1:ℕ):ℝ)≤(cap+1)*H N := by
      simp only [Nat.cast_one,log_one]
      exact mul_nonneg (by linarith only [cap0]) H0.le
    obtain ⟨xp, bounds⟩ :=
      AuxiliaryPrintedEndpoint.endpoint pos Mp qp (by decide : 0<(1:ℕ)) hp hL hUL bL bU t0 t1 qr pCost
    let L := outer κ N q h b t
    have xp : 0<L := by simpa [L] using xp
    have bounds : |log L-center κ W N|≤cost κ (cap+1) N := by simpa [L] using bounds
    have bigLog : log L≥log 2 := by
      have A := (lt_div_iff₀ Wp).mp lBig
      have B := (div_le_iff₀ α0).mp huge
      have C := (abs_le.mp bounds).1
      dsimp only [low] at A
      nlinarith only [A,B,C,log_nonneg (by norm_num : (1:ℝ)≤2)]
    obtain ⟨floPos, floLo, floHi⟩ := floorExpLog bigLog
    rw [exp_log xp] at floPos floLo floHi
    have logLo : low N≤log (⌊L⌋₊:ℕ) := by
      dsimp only [low]
      linarith only [floLo,(abs_le.mp bounds).1]
    have logHi : log (⌊L⌋₊:ℕ)≤high N := by
      dsimp only [high]
      linarith only [floHi,(abs_le.mp bounds).2]
    have logBig : 13≤⌊L⌋₊ := by
      have A := (lt_div_iff₀ Wp).mp lBig
      have B := (div_le_iff₀ α0).mp huge
      have l13 : log (13:ℝ)≤log ((⌊L⌋₊:ℕ):ℝ) := by
        nlinarith only [A,B,logLo,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
      exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<13) (Nat.cast_pos.mpr floPos)).mp l13
    have bLo : (r N/10)*Y N≤log (⌊L⌋₊:ℕ) := by
      have price : ((1/10:ℝ)*(Y N/H N))*workScale N < low N := by
        apply (lt_div_iff₀ Wp).mp
        change 0 < low N/workScale N - (1/10:ℝ)*(Y N/H N) at hLo
        linarith only [hLo]
      have eq : ((1/10:ℝ)*(Y N/H N))*workScale N=(r N/10)*Y N := by
        unfold workScale
        dsimp only [r]
        field_simp [H0.ne']
      rw [eq] at price
      exact price.le.trans logLo
    have bHi : log (⌊L⌋₊:ℕ)≤3*r N*Y N := by
      have price : high N < (3*(Y N/H N))*workScale N := by
        apply (div_lt_iff₀ Wp).mp
        change high N/workScale N - 3*(Y N/H N)<0 at hHi
        linarith only [hHi]
      have eq : (3*(Y N/H N))*workScale N=3*r N*Y N := by
        unfold workScale
        dsimp only [r]
        field_simp [H0.ne']
      rw [eq] at price
      exact logHi.trans price.le
    have logN : log (N:ℝ)=r N*workScale N :=
      (rootIdentity geo.1 geo.2.1).symm
    have mRoom : log ((M N:ℝ)*(V N:ℝ))≤log (N:ℝ) := by
      rw [logN]
      have a := (div_lt_iff₀ Wp).mp mCap
      exact a.le.trans (mul_le_mul_of_nonneg_right (by linarith only [root]) Wp.le)
    have hN : h≤N := by
      have p := (log_le_log_iff (mul_pos (Nat.cast_pos.mpr Mp)
        (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0<V N))) (Nat.cast_pos.mpr pos)).mp mRoom
      exact_mod_cast hUL.trans p
    have vlog : log (V N:ℝ)≤2*Y N := by
      exact ((div_le_div_iff_of_pos_right H0).mp (by
        change log (V N:ℝ)/H N-2*(Y N/H N)<0 at vCap
        rw [mul_div_assoc]
        linarith only [vCap]))
    have Klog : log (K:ℝ)≤10*Y N := by
      have kv : (K:ℝ)≤2*(V N:ℝ)^2 := by exact_mod_cast KV
      have u := log_le_log (Nat.cast_pos.mpr Kp : 0<(K:ℝ)) kv
      have posV : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      rw [log_mul (by norm_num) (pow_ne_zero _ posV.ne'), log_pow,Nat.cast_ofNat] at u
      linarith only [u,vlog,yOne,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have KN : K≤N := by
      apply Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr Kp) (Nat.cast_pos.mpr pos)).mp _)
      rw [logN]
      have A := yHigh
      exact Klog.trans (by nlinarith only [A, rTen, yp, mul_le_mul_of_nonneg_right rTen Wp.le])
    cases o with
    | ordinary =>
      have dRef : exp (-H N)≤ref (.ordinary (e:=bits κ a N)) ⌊L⌋₊ h := by
        have z := den q h b 1 t L qp (by decide) hp hL hUL bL bU t0 t1 qr pCost
          (by simpa only [Nat.cast_one,div_one,rpow_zero,mul_one] using div_le_self xp.le (by norm_num : (1:ℝ)≤2))
          (by simp [L])
        have E : α/(3*a)+eps≤1 := by
          dsimp only [eps]
          have less : α/(3*a)<1 := (div_lt_iff₀ (by positivity : 0<3*a)).mpr
            (by simpa only [one_mul,α] using loss)
          linarith only [less]
        change _ ≤ PhysicalSmoothProjection.density (2^bits κ a N) (((⌊L⌋₊:ℕ):ℝ)/((1:ℕ):ℝ))
        rw [Nat.cast_one,div_one,PhysicalSmoothProjection.density]
        have fee : exp (-H N)≤exp (-((α/(3*a)+eps)*H N)) :=
          exp_le_exp.mpr (by nlinarith only [E,H0.le])
        simpa only [Nat.cast_one,div_one,alphabet] using fee.trans z.2
      change 64≤bits κ a N ∧ 13≤⌊L⌋₊ ∧ exp (-H N)≤ref (.ordinary (e:=bits κ a N)) ⌊L⌋₊ h ∧ _
      have out := pay 0 (bits κ a N) h K ⌊L⌋₊ len G .ordinary hp hN Kp KN logBig Gp
        yLow yHigh (by
          simp only [FixedContentBand.index,Mode.edge,Nat.cast_one,div_one]
          change r N≤10*(log ((⌊L⌋₊:ℕ):ℝ)/Y N)
          rw [←mul_div_assoc]
          exact (le_div_iff₀ yp).mpr (by nlinarith only [bLo]))
        (by
          simp only [FixedContentBand.index,Mode.edge,Nat.cast_one,div_one]
          change log ((⌊L⌋₊:ℕ):ℝ)/Y N≤3*r N
          exact (div_le_iff₀ yp).mpr bHi)
        (fun p pp pb => by
          norm_num at pb
          have eq : p=1 := by omega
          rw [eq,Nat.cast_one,log_one]
          exact mul_nonneg (by norm_num) yp.le)
        dRef glog Klog long
      exact ⟨out.1,logBig,dRef,out.2⟩
    | octave P w lo hi wt =>
      change 2*P≤1 at hi
      have pp : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo
      omega
  · filter_upwards [twoV, yLB,timeTop.eventually_ge_atTop 100,
      InputDegreeScale.sizeTop.eventually_gt_atTop 0, InputDegreeScale.logTop.eventually_ge_atTop 1,
      geometry, eventually_gt_atTop (0:ℕ)] with N vCap yLo H100 jp logN geo pos
    intro angle anglePos angleCap Y' G
    have H0 : 0<H N := by linarith only [H100]
    have Y0 : (1/2:ℝ)*H N≤Y N := ((lt_div_iff₀ H0).mp yLo).le
    have yp : 0<Y N := (mul_pos (by norm_num : (0:ℝ)<1/2) H0).trans_le Y0
    have vLog : log (V N:ℝ)≤2*Y N := by
      apply (div_le_div_iff_of_pos_right H0).mp
      change log (V N:ℝ)/H N-2*(Y N/H N)<0 at vCap
      rw [mul_div_assoc]
      linarith only [vCap]
    have Vr : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have A : log angle ≤ log (8*(V N:ℝ)^2) := log_le_log anglePos angleCap
    rw [log_mul (by norm_num) (pow_ne_zero _ Vr.ne'),log_pow] at A
    norm_num only [Nat.cast_ofNat] at A
    have jp' : 0<(N.size:ℝ) := Nat.cast_pos.mpr jp
    have jlog := log_le_log jp' (show (N.size:ℝ)≤3*log (N:ℝ) by linarith only [logSize pos,logN])
    rw [log_mul (by norm_num) (by linarith : log (N:ℝ)≠0)] at jlog
    have lamH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1)
      (one_le_rpow geo.1 (by norm_num))
    have eP : 0<(((2^bits κ a N:ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    let C := 16*(N.size:ℝ)^11
    have Cp : 0<C := mul_pos (by norm_num) (pow_pos jp' _)
    refine ⟨mul_pos (mul_pos Cp eP) anglePos, ?_⟩
    change log (C*(((2^bits κ a N:ℕ):ℝ))*angle)≤2048*Y N
    rw [log_mul (mul_pos Cp eP).ne' anglePos.ne',log_mul Cp.ne' eP.ne']
    change log C+Y N+log angle≤2048*Y N
    rw [show log C=log 16+11*log (N.size:ℝ) by dsimp [C]; rw [log_mul (by norm_num) (pow_pos jp' _).ne',log_pow]; norm_num]
    change log (N.size:ℝ)≤log 3+lam N at jlog
    linarith only [Y0,vLog,A,H100,jlog,lamH,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end Wave3GOrdinaryProfile

#print axioms Wave3GOrdinaryProfile.latticeScales
#print axioms Wave3GOrdinaryProfile.rowBounds
