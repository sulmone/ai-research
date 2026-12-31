/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GRationalNearGuard
public import OriginalWeightedExcess
public import AuxiliaryRationalReference
public import OriginalMainProxyRadial
import all OriginalWeightedExcess
import all AuxiliaryRationalReference
import all OriginalMainProxyRadial

@[expose] public section

noncomputable section
namespace Wave3GRationalNearCells

open Real Finset Filter IntegerInputScales FifthChildRationalGrid FifthIncoming
open FifthOwnRationalPopulation RationalGridEnergy
open scoped Classical Topology
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

/-- Use the unfiltered smooth numerator and prime denominator counts
as a common rational reference. The q-coprime slices only shrink. -/
def reference (q y M V : ℕ) : ℝ :=
  ((nums y M V 1).card:ℝ)*(dens V).card/((M:ℝ)*q)

theorem cap_cell {q y j M V Q i k : ℕ} (M4 : 4≤M) (qp : q.Prime) (jp : 0<j)
    (hQ : Q∈fieldPrimes M)
    (capA : ((cell (nums y M V 1) (numeratorBin j M V 1) i).card:ℝ)≤
      2048*(nums y M V 1).card/(j:ℝ))
    (capB : ((cell (dens V) (denominatorBin j V) k).card:ℝ)≤64*(dens V).card/(j:ℝ)) :
    FifthChildRationalGrid.cellReference q y j M V Q i k≤524288*reference q y M V/(j:ℝ)^2 := by
  have nSub : childNumerators q y M V⊆nums y M V 1 := by
    intro n h
    simp only [childNumerators,nums,tagNumerators,mul_one,SmoothDenominatorMarginal.numerators,mem_filter] at h ⊢
    exact ⟨h.1,h.2.1,by simp⟩
  have dSub : childDenominatorsAt q V⊆dens V := filter_subset _ _
  have a := (Nat.cast_le.mpr (card_le_card (show
      cell (childNumerators q y M V) (vkey j M V) i⊆cell (nums y M V 1) (numeratorBin j M V 1) i from
      fun z hz => mem_filter.mpr ⟨nSub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩))).trans capA
  have b := (Nat.cast_le.mpr (card_le_card (show
      cell (childDenominatorsAt q V) (bkey j V) k⊆cell (dens V) (denominatorBin j V) k from
      fun z hz => mem_filter.mpr ⟨dSub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩))).trans capB
  have Qlo := (fieldPrimeData hQ).2.1
  have h : (M:ℝ)≤2*(Q.totient:ℝ) := by
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    exact_mod_cast (show M≤2*(Q-1) by omega)
  have kq : (q:ℝ)≤2*(q.totient:ℝ) := by
    rw [Nat.totient_prime qp]
    exact_mod_cast (show q≤2*(q-1) by have := qp.two_le;omega)
  have mP : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have qP : (0:ℝ)<q := Nat.cast_pos.mpr qp.pos
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have QT : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
  have prod := mul_le_mul kq h mP.le (show 0≤2*(q.totient:ℝ) by positivity)
  have counts := mul_le_mul a b (Nat.cast_nonneg _) (by positivity)
  unfold FifthChildRationalGrid.cellReference OriginalSmoothRationalGrid.reference reference
  rw [div_div]
  refine (div_le_div_of_nonneg_right counts (mul_nonneg qT.le QT.le)).trans ?_
  have top := div_le_div_of_nonneg_left
    (show 0≤(2048*(nums y M V 1).card/(j:ℝ))*(64*(dens V).card/(j:ℝ)) by positivity)
    (show 0<(q:ℝ)*M/4 by positivity)
    (show (q:ℝ)*M/4≤(q.totient:ℝ)*Q.totient by nlinarith only [prod])
  exact top.trans_eq (by ring)

/-- The actual binned numerator and denominator counts at all input
scales contributing to the guarded grid. -/
theorem cells_at (rh : RiemannHypothesis) {κ W : ℝ} (κp : 0<κ) (Wp : 0<W) :
    ∀ᶠ N : ℕ in atTop,∀e j : ℕ,64≤e →
    let V := AuxiliaryPrintedScales.alphabet κ W N
    let M := AuxiliaryPrintedScales.height κ N
    let y : ℕ := 2^e
    let X := tops M V 1
    let u := log (X:ℝ)/log (y:ℝ)
    1≤X → rootScale N≤4096*u → u≤rootScale N →
    u≤log (y:ℝ) → log (y:ℝ)≤u^4 →
    2≤j → log (j:ℝ)≤(W/16)*H N →
    exp (-(TiltedLimits.eta u))≤128/(j:ℝ) → 128/(j:ℝ)≤1/u →
    (∀i,((cell (nums y M V 1) (numeratorBin j M V 1) i).card:ℝ)≤2048*(nums y M V 1).card/(j:ℝ)) ∧
    (∀k,((cell (dens V) (denominatorBin j V) k).card:ℝ)≤64*(dens V).card/(j:ℝ)) := by
  obtain ⟨u₀,numsCap⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  let V := AuxiliaryPrintedScales.alphabet κ W
  have Vtop : Tendsto V atTop atTop := AuxiliaryRationalReference.alphTop κ W κp Wp
  have lower := (AuxiliaryPrintedScales.alphabetScale κ W κp Wp).eventually
    (lt_mem_nhds (half_lt_self Wp))
  filter_upwards [scaleTop.eventually_ge_atTop (4096*u₀),Vtop.eventually primePriceSmall,
    Vtop.eventually_ge_atTop 32,lower,timeTop.eventually_ge_atTop (512/W),timeTop.eventually_gt_atTop 0] with
    N big primeSmall V32 vLog reserve Hpos
  intro e j eWide Vn Mn y X u X1 uL uU Ylo Yhi j2 lhs rlo rhi
  have uLarge : u₀≤u := by linarith only [uL,big]
  have jp : 0<(j:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le j2)
  have yp : (1:ℝ)<y := Nat.one_lt_cast.mpr (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : e≠0))
  have yLog : 0<log (y:ℝ) := log_pos yp
  have eq : (X:ℝ)=exp (u*log (y:ℝ)) := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ yLog.ne',exp_log (Nat.cast_pos.mpr X1)]
  have capA := numsCap u uLarge e j Mn Vn 1 eWide j2 (by decide) X1 Ylo Yhi eq rlo rhi
  have vp : 0<(Vn:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le V32)
  have V1 : (1:ℝ)≤Vn := Nat.one_le_cast.mpr ((by decide : 1≤32).trans V32)
  have rhs : W/2*H N≤log (Vn:ℝ) := ((lt_div_iff₀ Hpos).mp vLog).le
  have cap : (32:ℝ)*j≤(Vn:ℝ)^(1/4:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) jp) (rpow_pos_of_pos vp _)).mp
    rw [log_mul (by norm_num) jp.ne',log_rpow vp]
    have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
    have r := (div_le_iff₀ Wp).mp reserve
    linarith only [lhs,rhs,l,r]
  have sub : 32*(j:ℝ)≤Vn := cap.trans ((rpow_le_rpow_of_exponent_le V1 (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one _))
  have jV : j≤Vn := Nat.cast_le.mp (show (j:ℝ)≤Vn by linarith only [sub,jp])
  have pbound : primePrice Vn≤(Vn:ℝ)/(32*j) := primeSmall.trans
    ((le_div_iff₀ (mul_pos (by norm_num) jp)).mpr (by
      have b := mul_le_mul_of_nonneg_right cap (rpow_nonneg vp.le (3/4:ℝ))
      rw [←rpow_add vp,show (1/4:ℝ)+3/4=1 by norm_num,rpow_one] at b
      simpa only [mul_comm] using b))
  exact ⟨capA,fun k => denominatorCell rh (by omega : 0<j) jV V32 pbound k⟩

/-- Both the printed angle bins and the coarser center-guard bins
fit the same smooth-window arithmetic. -/
theorem meshes_at_input {W : ℝ} (Wp : 0<W) :
    ∀ᶠ N : ℕ in atTop,∀u : ℝ,rootScale N≤4096*u → u≤rootScale N →
      ∀j : ℕ,j=ShortDescent.angleBins N ∨ j=N.size^3 →
      2≤j ∧ log (j:ℝ)≤(W/16)*H N ∧
      exp (-(TiltedLimits.eta u))≤128/(j:ℝ) ∧ 128/(j:ℝ)≤1/u := by
  filter_upwards [meshRanges,OriginalMainProxyRadial.sizePrice,Dtop.eventually_ge_atTop 2,
    OriginalWeightedExcess.meshPrices 0 20 (W/16) le_rfl (by norm_num) (by positivity),
    InputDegreeScale.sizeTop.eventually_ge_atTop 16,geometry,eventually_gt_atTop (0:ℕ)] with
    N mesh size d2 reserve big geo Np
  intro u uL uU j js
  let d := D N
  let J := (ShortDescent.angleBins N:ℝ)
  let j₀ := (N.size:ℝ)
  have d1 : 1≤d := geo.1
  have dp := zero_lt_one.trans_le d1
  have Jp : 0<J := Nat.cast_pos.mpr reserve.1
  have jBig : 16≤j₀ := Nat.cast_le.mpr big
  have jP : 0<j₀ := (by norm_num : (0:ℝ)<16).trans_le jBig
  have l2 : log 2≤log d := log_le_log (by norm_num : (0:ℝ)<2) d2
  have Jbound : (j₀)^3≤J := by
    have large : d^(20:ℝ)≤J := by
      have p : 1/J≤d^(-(20:ℝ)) := by
        have b := reserve.2.1
        change 1/J≤d^(-(0*B N+20)) at b
        simpa only [zero_mul,zero_add] using b
      rw [rpow_neg dp.le,←one_div,div_le_div_iff₀ Jp (rpow_pos_of_pos dp _),one_mul,one_mul] at p
      exact p
    have v : j₀≤d^6 := by
      apply size.trans
      rw [←rpow_natCast,rpow_def_of_pos dp,exp_le_exp]
      have LL : L N≤2*log d := by
        change log (2*d)≤_
        rw [log_mul (by norm_num) dp.ne']
        linarith only [l2]
      norm_num only [Nat.cast_ofNat]
      linarith only [LL]
    apply (pow_le_pow_left₀ jP.le v 3).trans
    rw [←pow_mul,←rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le d1 (by norm_num)).trans large
  have hiJ : log J≤(W/16)*H N := by
    have q := log_le_log (mul_pos Jp (exp_pos _)) (show J*exp (-(W/16)*H N)≤(1:ℝ) from
      reserve.2.2.trans (rpow_le_one_of_one_le_of_nonpos d1 (by norm_num)))
    rw [log_mul Jp.ne' (exp_pos _).ne',log_exp,log_one] at q
    linarith only [q]
  have b := mesh.2.2 u uL uU
  rcases js with h|h
  · subst j
    exact ⟨mesh.1,hiJ,b.1,b.2⟩
  · subst j
    have j2 : 2≤N.size^3 := by
      have z := pow_le_pow_left₀ (by decide : 0≤16) big 3
      omega
    have bigD : d≤j₀ := by
      have z := log_le_log (Nat.cast_pos.mpr Np)
        (Nat.cast_le.mpr (Nat.lt_size_self N).le)
      rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at z
      have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) jP.le
      have h : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
      have k := mul_le_mul_of_nonneg_left geo.2.1 dp.le
      linarith only [z,a,h,k]
    have ar : rootScale N≤d := by
      change d^(1/3:ℝ)≤d
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le d1 (by norm_num : (1/3:ℝ)≤1)
    have uP : 0<u := pos_of_mul_pos_right ((rpow_pos_of_pos dp (1/3:ℝ)).trans_le uL) (by norm_num)
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16) jBig 2
    have dl : 128*u≤j₀^3 := by
      have a := mul_le_mul_of_nonneg_left (uU.trans (ar.trans bigD)) (by norm_num : (0:ℝ)≤128)
      have b := mul_le_mul_of_nonneg_right sq jP.le
      nlinarith only [a,b,jP.le]
    have upper : 128/((N.size^3:ℕ):ℝ)≤1/u := by
      rw [Nat.cast_pow,div_le_div_iff₀ (pow_pos jP _) uP,one_mul]
      exact dl
    have lower : exp (-(TiltedLimits.eta u))≤128/((N.size^3:ℕ):ℝ) :=
      b.1.trans (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega : 0<N.size^3))
        (by simpa only [Nat.cast_pow,FifthChildRationalGrid.meshEq,J,j₀] using Jbound))
    have h := (log_le_log (pow_pos jP 3) Jbound).trans hiJ
    exact ⟨j2,by simpa only [Nat.cast_pow] using h,lower,upper⟩

end Wave3GRationalNearCells

#print axioms Wave3GRationalNearCells.cap_cell
#print axioms Wave3GRationalNearCells.cells_at
#print axioms Wave3GRationalNearCells.meshes_at_input
