/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorCloseCells
public import Wave3GMainMarkedAllowance
import all MainRoutedPoolPrices

@[expose] public section

noncomputable section
namespace Wave3GMainFloorRationalGates

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open AuxiliaryPrintedScales FifthChildRationalGrid RationalSampling RationalGridEnergy
open TenScreenSchedule
open scoped Classical Topology

open private finiteTagAllowance from MainRoutedPoolPrices

set_option maxRecDepth 17800
set_option maxHeartbeats 11400000

/-- The actual last-active box has controlled rational cells even
when the incoming prime is below the search width. -/
theorem close (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {w : ℝ}
    (wlo : 959/1000 ≤ w) (whi : w ≤ 973/1000) :
    ∀ᶠ N : ℕ in atTop,∀ (q : ℕ) [Fact q.Prime],
    alphabet delta_10 (47/50) N ≤ q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let M := height delta_10 N
    let V := alphabet delta_10 w N
    let y := alphabet delta_10 1000 N
    let J := mesh N
    let m := childReference q y M V
    exp ((2*w-97/100-1/delta_10/(3*1000)-1/1000)*H N) ≤ m ∧
    markedMean q M (fun Q r s=>((FifthChildSlopeGrid.pairSet J (childBox q y M V Q r s)).card:ℝ)) ≤ Wave3GMainFloorCloseCells.constant*m^2/(J:ℝ) := by
  let δ := delta_10
  let V := alphabet δ w
  let M := height δ
  let e := bits δ 1000
  let y := alphabet δ 1000
  let U := alphabet δ 1
  have δp : 0<δ := by norm_num [δ,delta_10]
  have wp : 0 < w := (by norm_num : (0:ℝ) < 959/1000).trans_le wlo
  obtain ⟨C,C0,applyClose⟩ := Wave3GMainFloorCloseCells.close grh
  obtain ⟨T,cut⟩ := eventually_atTop.mp (numeratorCellFromRH rh)
  obtain ⟨Lo,Hi⟩ := AuxiliaryRationalNumerators.scales δ w 0 δp wp
  have ye := alphabetScale δ 1000 δp (by norm_num)
  have axes := AuxiliaryUniformDensity.axesBoth (1/δ) 1000 (1/1000) T
    (one_div_pos.mpr δp) (by norm_num) (by norm_num)
    (AuxiliaryRationalNumerators.lower δ w 0) (AuxiliaryRationalNumerators.upper δ w) e Lo Hi ye
  have fit (r : ℝ) (rp : 0 < r) :
      ∀ᶠ N : ℕ in atTop, (alphabet δ r N)^2 ≤ M N ∧ alphabet δ r N ≤ 3*M N/4 := by
    filter_upwards [AuxiliaryFieldGeometry.alphabetPower δ δ r (1/2) δp δp rp (by norm_num),
      (AuxiliaryRationalReference.alphTop δ r δp rp).eventually_ge_atTop 2] with N a two
    rw [←sqrt_eq_rpow] at a
    have h := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp a
    have t : (alphabet δ r N)^2 ≤ M N := by exact_mod_cast h
    have s := (Nat.mul_le_mul_right (alphabet δ r N) two).trans (by simpa only [pow_two] using t)
    exact ⟨t,by omega⟩
  have hLimit := AuxiliaryFieldGeometry.heightTop δ δp
  have vLimit := AuxiliaryRationalReference.alphTop δ w δp wp
  have lower := Stage2RelaxedCarrier.relaxed_reference_floor rh
    (d:=δ) (W:=w) (dA:=δ) (A:=1000) (dP:=δ) (P:=1) (dQ:=δ) (Q:=47/50) (Z:=97/100) (ε:=1/1000)
    δp wp δp (by norm_num) δp (by norm_num) δp (by norm_num) (by norm_num) (by norm_num [δ,delta_10])
  have numfloor := Stage2RelaxedCarrier.tagged_numerator_floor rh
    (d:=δ) (W:=w) (dA:=δ) (A:=1000) (dP:=δ) (P:=1) (dQ:=δ) (Q:=47/50) (ε:=1/1000)
    δp wp δp (by norm_num) δp (by norm_num) δp (by norm_num) (by norm_num) (by norm_num [δ,delta_10])
  have smallV := (alphabetScale δ w δp wp).eventually (lt_mem_nhds
    (show (94/100:ℝ) < w from (by norm_num : (94/100:ℝ) < 959/1000).trans_le wlo))
  have grow := ((tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp vLimit))).eventually_ge_atTop (128:ℝ)
  filter_upwards [lower,numfloor,axes,AuxiliaryRationalNumerators.endpoint δ w 0 δp wp,
    Lo.eventually (lt_mem_nhds (by norm_num [δ,delta_10] : (2/5:ℝ) < 1/δ)),
    meshRanges,fit w wp,fit 1000 (by norm_num),fit 1 (by norm_num),
    hLimit.eventually_ge_atTop 32,vLimit.eventually_ge_atTop 32,
    hLimit.eventually AuxiliaryFieldGeometry.priceSmall,vLimit.eventually primePriceSmall,
    (heightScale δ δp).eventually (gt_mem_nhds (by norm_num [δ,delta_10] : 1/δ<(5/4:ℝ))),
    (alphabetScale δ 1 δp (by norm_num)).eventually (lt_mem_nhds (by norm_num : (97/100:ℝ) < 1)),
    (alphabetScale δ (47/50) δp (by norm_num)).eventually (lt_mem_nhds (by norm_num : (93/100:ℝ) < 47/50)),
    Wave3GMainMarkedAllowance.tag_price (2*C) (by positivity),
    Wave3GMainFloorRationalEnergy.paid_grid rh,MainInternalRationalCells.meshLog (by norm_num : (0:ℝ) < 1/1000),
    smallV,(alphabetScale δ w δp wp).eventually (gt_mem_nhds (whi.trans_lt (by norm_num : (973/1000:ℝ) < 1))),grow,(tendsto_exp_mul_div_rpow_atTop 2 (93/100) (by norm_num : (0:ℝ) < 93/100)).comp timeTop |>.eventually_ge_atTop (16:ℝ),
    timeTop.eventually_ge_atTop 10000, scaleTop.eventually_ge_atTop 100000,geometry]
    with N lower numfloor axes endpoint Xlo mesh vfit yfit ufit M32 V32 Mprice vPrice Mhi Uhi qLow tag paid
      meshSmall Vlo Vhi grow growq Hbig rBig geo
  intro q inst qmin qcap M₀ V₀ y₀ J m
  have pp : 0 < M₀ := (by decide : 0 < 32).trans_le M32
  have vp : 0 < V₀ := (by decide : 0 < 32).trans_le V32
  have qp := (Fact.out : q.Prime).pos
  have qr : (0:ℝ) < q := Nat.cast_pos.mpr qp
  have vr : (0:ℝ) < V₀ := Nat.cast_pos.mpr vp
  have vl : (1:ℝ) < V₀ := Nat.one_lt_cast.mpr ((by decide : 1 < 32).trans_le V32)
  have mr : (0:ℝ) < M₀ := Nat.cast_pos.mpr pp
  have Hp : 0 < H N := by linarith only [Hbig]
  have r0 : 0 < rootScale N := by linarith only [rBig]
  have Wp : 0 < workScale N := mul_pos r0 Hp
  have jp : 0 < J := (by decide : 0 < 2).trans_le mesh.1
  have Jr : (0:ℝ) < J := Nat.cast_pos.mpr jp
  have qlower : (93/100:ℝ)*H N ≤ log (q:ℝ) :=
    ((lt_div_iff₀ Hp).mp qLow).le.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
      (Nat.cast_le.mpr qmin))
  have qM : q ≤ 3*M₀/4 := by
    apply le_trans _ ufit.2
    apply Nat.cast_le.mp ((log_le_log_iff qr (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp _)
    exact qcap.trans ((lt_div_iff₀ Hp).mp Uhi).le
  have Mu : log (M₀:ℝ) ≤ (5/4:ℝ)*workScale N := ((div_lt_iff₀ Wp).mp Mhi).le
  have vL : (94/100:ℝ)*H N ≤ log (V₀:ℝ) := ((lt_div_iff₀ Hp).mp Vlo).le
  have Vlog := log_pos vl
  have Mlog := log_pos (Nat.one_lt_cast.mpr ((by decide : 1 < 32).trans_le M32))
  have env : 0 < envSize M₀ :=
    (div_pos (sq_pos_of_pos mr) (mul_pos (by norm_num) Mlog)).trans_le (envLower rh M32 Mprice)
  have ref := lower q 1 (by decide) (Nat.pow_pos (by decide)) (Or.inr ⟨Fact.out,qmin⟩)
    (by simpa only [Nat.cast_one,log_one,zero_add] using qcap)
  rw [←Wave3GMainFloorRational.reference (Fact.out : q.Prime)] at ref
  have mL : exp (H N/2) ≤ m := by
    apply le_trans (exp_le_exp.mpr _) ref
    have t : (1/2:ℝ) ≤ 2*w-97/100-1/δ/(3*1000)-1/1000 := by norm_num [δ,delta_10]; linarith only [wlo]
    have h := mul_le_mul_of_nonneg_right t Hp.le
    linarith only [h]
  refine ⟨ref,?_⟩
  have gpaid := paid qp M32 V32 vfit.1 Mu Mprice mL
  let X := tops M₀ V₀ 1
  have X1 := endpoint 1 (by decide) (by simp)
  have xp : (0:ℝ) < X := Nat.cast_pos.mpr X1.1
  obtain ⟨uL,e64,uT,uU,uy,yu,eq⟩ := axes (X:ℝ) xp X1.2.1 X1.2.2
  let u := AuxiliaryUniformDensity.index e N X
  have lo : rootScale N ≤ 4096*u := by norm_num [δ,delta_10] at uL; linarith only [uL,r0]
  have hi : u ≤ rootScale N := by norm_num [δ,delta_10] at uU; linarith only [uU,r0]
  obtain ⟨rL,rU⟩ := mesh.2.2 u lo hi
  have base := cut u uT (e N) J M₀ V₀ 1 e64 mesh.1 (by decide) X1.1 uy yu eq rL rU
  let A := tagNumerators q y₀ M₀ V₀ 1
  let D := FifthOwnRationalPopulation.dens V₀
  let E := childDenominatorsAt q V₀
  have num := numfloor q 1 (by decide) (Nat.pow_pos (by decide)) (Or.inr ⟨Fact.out,qmin⟩)
  have loss : 1/δ/(3*1000)+1/1000 ≤ 1/100 := by norm_num [δ,delta_10]
  have expSmall : exp (-(1/100:ℝ)*H N) ≤ exp (-((1/δ/(3*1000)+1/1000)*H N)) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right loss Hp.le])
  have aLower : (X:ℝ)*exp (-(1/100:ℝ)*H N)/16 ≤ A.card :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left expSmall xp.le) (by norm_num)).trans num.2
  have qLarge : 16*exp ((1/100:ℝ)*H N) ≤ (q:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) qr).mp
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [qlower,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have qCost : (X:ℝ)/q ≤ (X:ℝ)*exp (-(1/100:ℝ)*H N)/16 := by
    apply (div_le_div_of_nonneg_left xp.le (mul_pos (by norm_num) (exp_pos _)) qLarge).trans_eq
    rw [show (-(1/100:ℝ))*H N=-((1/100:ℝ)*H N) by ring,exp_neg]
    ring
  have aCount : ((nums y₀ M₀ V₀ 1).card:ℝ) ≤ 2*A.card := by
    have d : ((nums y₀ M₀ V₀ 1).card:ℝ) ≤ A.card+((X/q:ℕ):ℝ) := by
      exact_mod_cast AuxiliaryTaggedPopulation.eraseTag q 1 y₀ M₀ V₀ (Fact.out : q.Prime)
    have e : ((X/q:ℕ):ℝ) ≤ (X:ℝ)/q := (le_div_iff₀ qr).mpr (by exact_mod_cast Nat.div_mul_le_self X q)
    linarith only [d,e,qCost,aLower]
  have numCell (i : ℕ) :
      ((cell (childNumerators q y₀ M₀ V₀) (vkey J M₀ V₀) i).card:ℝ) ≤ 4096*(childNumerators q y₀ M₀ V₀).card/(J:ℝ) := by
    rw [Wave3GMainFloorRational.oneNum]
    have sub : cell A (numeratorBin J M₀ V₀ 1) i⊆cell (nums y₀ M₀ V₀ 1) (numeratorBin J M₀ V₀ 1) i := by
      intro x hx
      obtain ⟨hx,hk⟩ := mem_filter.mp hx
      obtain ⟨r,sm,_⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,sm,Nat.coprime_one_right _⟩,hk⟩
    have a := (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
    have b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left aCount (by norm_num : (0:ℝ) ≤ 2048)) Jr.le
    apply a.trans ((base i).trans (b.trans_eq _))
    dsimp only [A]
    ring
  have Jcost : 32*(J:ℝ) ≤ (V₀:ℝ)^(1/4:ℝ) := (log_le_log_iff (mul_pos (by norm_num) Jr)
      (rpow_pos_of_pos vr _)).mp (by
    rw [log_mul (by norm_num) Jr.ne',log_rpow vr]
    linarith only [meshSmall,vL,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)])
  have Jfit := Jcost.trans ((rpow_le_rpow_of_exponent_le vl.le (by norm_num)).trans_eq (rpow_one _))
  have jv : J ≤ V₀ := Nat.cast_le.mp (show (J:ℝ) ≤ V₀ by linarith only [Jfit,Jr])
  have denPrice : primePrice V₀ ≤ (V₀:ℝ)/(32*(J:ℝ)) := vPrice.trans
    ((le_div_iff₀ (mul_pos (by norm_num) Jr)).mpr (by
      have t := mul_le_mul_of_nonneg_right Jcost (rpow_nonneg vr.le (3/4:ℝ))
      rw [←rpow_add vr,show (1/4:ℝ)+3/4=1 by norm_num,rpow_one] at t
      simpa only [mul_comm] using t))
  have denPrice' := denPrice.trans (div_le_div_of_nonneg_left vr.le (by norm_num : (0:ℝ) < 32)
    (by linarith only [show (1:ℝ) ≤ J from Nat.one_le_cast.mpr jp]))
  have denD : (V₀:ℝ)/(8*log (V₀:ℝ)) ≤ D.card := denominatorCount rh V32 denPrice'
  have enough : 128 ≤ (V₀:ℝ)/log (V₀:ℝ) := by
    change 128≤exp (log (V₀:ℝ))/(log (V₀:ℝ))^1 at grow
    simpa only [pow_one,exp_log vr] using grow
  have bigD : 2 ≤ D.card := by
    have a := (le_div_iff₀ Vlog).mp enough
    have b := (le_div_iff₀ (mul_pos (by norm_num) Vlog)).mpr
      (show 2*(8*log (V₀:ℝ)) ≤ (V₀:ℝ) by linarith only [a,Vlog])
    exact Nat.cast_le.mp (b.trans denD)
  have halfDen : (D.card:ℝ) ≤ 2*E.card := by
    have d : D.card ≤ E.card+1 := by
      rw [show E=D.erase q by
        have t := (Wave3GMainFloorRational.oneDen (V:=V₀) (Fact.out : q.Prime)).trans
          (Finset.erase_eq_of_notMem (s:=D.erase q) (a:=1) (fun h=>
            ((denominatorData (mem_of_mem_erase h)).1.ne_one rfl)))
        exact t]
      by_cases hm : q∈D
      · rw [card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]
        omega
    exact_mod_cast (show D.card ≤ 2*E.card by omega)
  have denCell (k : ℕ) :
      ((cell (childDenominatorsAt q V₀) (bkey J V₀) k).card:ℝ) ≤ 128*(childDenominatorsAt q V₀).card/(J:ℝ) := by
    have sub : cell E (denominatorBin J V₀) k⊆cell D (denominatorBin J V₀) k := by
      intro x hx
      obtain ⟨hx,hk⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hk⟩
    have a := (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
    have b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left halfDen (by norm_num : (0:ℝ) ≤ 64)) Jr.le
    exact a.trans ((denominatorCell rh jp jv V32 denPrice k).trans (b.trans_eq (by ring)))
  have qPrice : 16*log (V₀:ℝ) ≤ (q:ℝ) := by
    have W2 : workScale N ≤ (H N)^2 := by
      have z : rootScale N ≤ H N := le_mul_of_one_le_right r0.le geo.2.1
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right z Hp.le
    have expq : exp ((93/100:ℝ)*H N) ≤ (q:ℝ) := (le_log_iff_exp_le qr).mp qlower
    have vH : log (V₀:ℝ) ≤ H N := by simpa only [one_mul] using ((div_lt_one Hp).mp Vhi).le
    change 16 ≤ exp ((93/100:ℝ)*H N)/(H N)^(2:ℝ) at growq
    rw [rpow_two] at growq
    exact (mul_le_mul_of_nonneg_left (vH.trans (le_self_pow₀ (by linarith only [Hbig]) (by decide))) (by norm_num : (0:ℝ) ≤ 16)).trans
      (((le_div_iff₀ (sq_pos_of_pos Hp)).mp growq).trans expq)
  have allow (Q : ℕ) (hQ : Q∈fieldPrimes M₀) : childAllowance C q M₀ V₀ Q ≤ m/(J:ℝ)^2 := by
    have qX : log (q:ℝ) ≤ (2/5:ℝ)*log (X:ℝ) := by
      have a := ((lt_div_iff₀ Wp).mp Xlo).le.trans X1.2.1
      have b := mul_le_mul_of_nonneg_right rBig Hp.le
      change 100000*H N ≤ workScale N at b
      linarith only [qcap,a,b,Hp]
    have t : (X:ℝ)*exp (-(4*H N)) ≤ 2*A.card := by
      apply le_trans _ ((mul_le_mul_of_nonneg_left aLower (by norm_num : (0:ℝ) ≤ 2)))
      have b : exp (-(4*H N)) ≤ exp (-(1/100:ℝ)*H N)/8 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
        rw [mul_comm,←exp_log (by norm_num : (0:ℝ) < 8),←exp_add,exp_le_exp]
        linarith only [Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
      calc
        _ ≤ (X:ℝ)*(exp (-(1/100:ℝ)*H N)/8) := mul_le_mul_of_nonneg_left b xp.le
        _ = _ := by ring
    have bill := tag q X (A.card:ℝ) qp X1.1 (((lt_div_iff₀ Wp).mp Xlo).le.trans X1.2.1) qX t
    have c := finiteTagAllowance (C:=2*C*(J:ℝ)^2) (by positivity) (q:=q) (X:=X) (A.card:ℝ)
      M32 V32 qp hQ denD qPrice bill
    have su : E⊆D := filter_subset _ _
    have mono : OriginalSmoothRationalGrid.allowance C Q q X (V₀+1) E ≤ OriginalSmoothRationalGrid.allowance C Q q X (V₀+1) D := by
      unfold OriginalSmoothRationalGrid.allowance
      gcongr
    have eq : OriginalSmoothRationalGrid.allowance (2*C*(J:ℝ)^2) Q q X (V₀+1) D=
        2*(J:ℝ)^2*OriginalSmoothRationalGrid.allowance C Q q X (V₀+1) D := by
      unfold OriginalSmoothRationalGrid.allowance
      ring
    rw [eq] at c
    have t := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left halfDen (Nat.cast_nonneg A.card)) mr.le) qr.le
    have te : ((A.card:ℝ)*(2*E.card)/M₀)/(q:ℝ)=2*m := by
      unfold m childReference
      rw [Wave3GMainFloorRational.oneNum]
      dsimp only [A,E]
      ring
    rw [te] at t
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 2*(J:ℝ)^2 by positivity)).mp
    have a := mul_le_mul_of_nonneg_left mono (show (0:ℝ) ≤ 2*(J:ℝ)^2 by positivity)
    exact a.trans (c.trans (t.trans_eq (by field_simp [Jr.ne'])))
  exact applyClose jp M32 vp yfit.2 vfit.2 qM env numCell denCell allow (paid qp M32 V32 vfit.1 Mu Mprice mL)

end Wave3GMainFloorRationalGates

#print axioms Wave3GMainFloorRationalGates.close
