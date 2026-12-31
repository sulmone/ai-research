/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOctaveResidualBudgetCm
public import RetimedWideOctaveProxyMomentsCm
public import RetimedWideOctaveLoadCm
public import RetimedWideGridEnergyCm
public import RetimedWideRationalSecondCm
public import RetimedWideResidualRateCm
public import AuxiliaryObservedHalfTail
import all AuxiliaryObservedHalfTail
import all LateAuxiliaryMarkNormalization

@[expose] public section

/-! The full within-octave second moment on the original physical
child-mark law. The scalar reference envelope is paid separately. -/
noncomputable section
namespace RetimedWideOctaveEnergyCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryOriginalMoment ActualFieldDegree PhysicalPointTest
open AuxiliaryCompletedLaw (expectation observed)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales (levelY)
open OriginalMainProxyConcentration (error)
open RetimedWideOrdinaryGeometryCm (Window)
open RetimedWideGeometryCm (degreeRate rationalCap)
open FifthOwnRationalPopulation (mesh envLower)
open AuxiliaryTaggedEnergy (labels)
open private admissibleLabel from LateAuxiliaryMarkNormalization
open scoped Classical BigOperators Topology

set_option maxRecDepth 23000
set_option maxHeartbeats 9900000

private theorem count_first {q p y M V : ℕ} [NeZero q] (env : 0<envSize M)
    (m : ℝ) (mp : 0 < m) (bound : avg q M (fun Q t=>(count q p y M V Q t)^2)≤40*m^2) :
    avg q M (count q p y M V)≤21*m := by
  have per (x : ℝ) : x≤(1/(2*m))*x^2+m/2 := by
    have h : x≤(x^2+m^2)/(2*m) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg (x-m)])
    exact h.trans_eq (by field_simp [mp.ne'])
  have cmp := avgMono (q:=q) (M:=M)
    (fun Q (_ : Q∈fieldPrimes M) t (_ : t∈labels q M Q)=>per (count q p y M V Q t))
  rw [avgAdd,avgScale] at cmp
  have norm := mul_le_mul_of_nonneg_left bound (one_div_nonneg.mpr (by positivity : 0≤2*m))
  have mid : (1/(2*m))*(40*m^2)=20*m := by field_simp [mp.ne']; ring
  rw [mid] at norm
  exact cmp.trans ((add_le_add norm (avgConst (half_pos mp).le env)).trans
    (by linarith only [mp]))

theorem marked (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K dr T η γ : ℝ} (lo : 95/100≤β) (hi : β≤24/25)
    (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K)
    (drp : 0<dr) (tp : 0<T) (ηp : 0<η) (γp : 0<γ) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p e₀ P : ℕ, [Fact q.Prime] →
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let e := bits dc Yc N
      let m := AuxiliaryTaggedPopulation.reference q p y M V
      n+2=degree d N → 2<q → 0<p → p.Coprime q → N.Coprime p →
      p≤alphabet dr T N → q≤alphabet dr T N → (1/2:ℝ)*H N≤log (q:ℝ) →
      log (q:ℝ)≤K*H N → (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
      (∀l : ℕ,0<l → l≤2^e₀ → log (l:ℝ)≤K*H N ∧ log (l:ℝ)≤7*levelY e) →
      exp (η*H N)≤(P:ℝ) → ∀ lower : 2^e≤P, ∀ upper : 2*P≤2^e₀,
      ∀ F : Polynomial (ZMod 2), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F) (large : 64≤N.size) (b : ℝ),
      let o : Mode e₀ e 1 (by norm_num) := .octave P (fun _=>1) lower upper (fun _ _=>⟨le_rfl,le_rfl⟩)
      0<b → exp ((1/2:ℝ)*H N)≤ m → exp (γ*H N)≤b*m →
      (∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ s : ZMod q,admissible q Q r s →
        ∀ v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
        ref o.ask ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs≤b) →
      let u := AuxiliaryActualRootLaw.sampler N large
      markedMean u M base.form (fun Q r (s : ZMod q) xs=>
        (RetimedWideOctaveLoadCm.count p y M V Q r (base.form Q r) s xs o.ask)^2)≤(125*(b*m))^2 := by
  let δ := degreeRate β
  have bp := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have wp := bp.trans_le geom.wide
  have ap : 0<rationalCap := by norm_num [rationalCap]
  let C : ℝ := 13*(2*(2097153:ℝ)^2+2)
  have Cpos : 0<C := by unfold C; positivity
  let ht := AuxiliaryFieldGeometry.heightTop δ dp
  let char := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [RetimedWideOctaveResidualBudgetCm.field rh grh lo hi geom cutDegree cap ηp,
    RetimedWideOctaveProxyMomentsCm.field rh grh lo hi geom cutDegree cap ηp,
    RetimedWideGridEnergyCm.close rh char lo hi wp drp tp,
    RetimedWideRationalSecondCm.actual rh char dp wp dp ap drp tp,
    RetimedWideResidualRateCm.polynomial,LateAuxiliaryResidualRates.separated,
    LateAuxiliaryRates.expPrice 1 650020 γ one_pos (by norm_num) γp,
    LateAuxiliaryRates.meshPrice C 650272 Cpos (by norm_num),
    RetimedWideRootTransferCm.finite dp.le cap,RetimedWideCompletedDebtCm.bound dp.le cap,
    ht.eventually_ge_atTop 32,ht.eventually AuxiliaryFieldGeometry.priceSmall,
    FifthOwnRationalPopulation.meshRanges,InputDegreeScale.sizeTop.eventually_gt_atTop 0,
    IntegerInputScales.geometry,IntegerInputScales.schedule 2,AuxiliaryObservedHalfTail.proxyPrices] with
      N residue proxy close rational poly far diag near transfer complete M32 Mprice grid size geo sched proxyPrice
  intro n q p e₀ P inst d M V y e m deg q2 pp cop tag pcap top ql qcap rough logs exponent lower upper
    F mon irr degreeF base large b o bpos mLow volume envelope u
  let _ : Fact q.Prime := inst
  have pr := inst.out
  let _ : NeZero q := ⟨pr.ne_zero⟩
  let f := base.form
  let w := AuxiliaryPrintedNativeMoments.weight (q:=q) N f
  let S := AuxiliaryTaggedPoints.points q p y M V
  let number := count q p y M V
  let closeCount := AuxiliaryClosePairs.count N q p y M V
  let density := fun Q r v => ref o.ask ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs
  let Z := fun Q r s c => ∑ v∈S Q r s,(test o.ask).read (FifthChildPointCase.value q Q r (f Q r) v c)
  have mpos := (exp_pos _).trans_le mLow
  have productPos : 0<b*m := mul_pos bpos mpos
  have Vone : 1≤b*m := (one_le_exp (mul_nonneg γp.le (by
    have d := (pow_nonneg (by linarith only [sched.2.1] : 0≤L N) 16).trans sched.2.2.2.2.2.2.1
    exact d))).trans volume
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
    (envLower rh M32 Mprice)
  have r2 := (rational q p pp cop pcap top (Or.inr pr) mLow).1
  have r1 := count_first env m mpos r2
  have cl := close q p (by infer_instance) pp cop pcap top (Or.inr ⟨pr,ql⟩) mLow
  have seed1 : (D N)^(-7*B N)≤1 :=
    rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [sched.2.2.2.2.1])
  have priceD : RetimedWideResidualRateCm.diag N≤b*m := by
    have a := diag.trans seed1
    rw [one_mul,neg_mul,exp_neg,←div_eq_mul_inv] at a
    have p := (div_le_iff₀ (exp_pos (γ*H N))).mp a
    exact poly.2.1.trans ((by simpa only [one_mul] using p : (D N)^(650020:ℝ)≤exp (γ*H N)).trans volume)
  have priceN : RetimedWideResidualRateCm.near N*(C/(mesh N:ℝ))≤1 := by
    have e : 1≤(exp (68*L N))^2 := one_le_pow₀ (n:=2)
      (one_le_exp (by linarith only [sched.2.1]))
    have ou := (le_mul_of_one_le_right poly.2.2.1 e).trans poly.2.2.2
    have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ou Cpos.le) (Nat.cast_nonneg (mesh N))
    calc
      _ = C*RetimedWideResidualRateCm.near N/(mesh N:ℝ) := by ring
      _ ≤ _ := a.trans (near.trans seed1)
  have far0 : 0≤LateAuxiliaryResidualSquare.separatedCost N :=
    add_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (rpow_nonneg (zero_le_one.trans geo.1) _)
  have priceF : LateAuxiliaryResidualSquare.separatedCost N≤1 := by linarith only [far,seed1,far0]
  have positive (Q : ℕ) (_ : Q∈fieldPrimes M) (r : ℕ) (_ : r∈offsets M)
      (s : ZMod q) (adm : admissible q Q r s) : 0 < mass (Q:=Q) (r:=r) N (f Q r) s :=
    (complete n q Q r deg qcap (Or.inr ⟨pr,q2⟩) (f Q r) s (Or.inr adm)).1
  have localBound (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun c=>(Z Q t.1 t.2 c)^2) ≤
        1+2*(RetimedWideResidualRateCm.diag N*b*number Q t+
          RetimedWideResidualRateCm.near N*b^2*closeCount Q t+
          (LateAuxiliaryResidualSquare.separatedCost N+4)*b^2*(number Q t)^2) := by
    obtain ⟨r,s⟩ := t
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have adm := (admissibleLabel (Or.inr pr) ht).resolve_left pr.ne_one
    have live := positive Q hQ r hr s adm
    let E := expectation (Q:=Q) (r:=r) N (f Q r) s
    let J := S Q r s
    let Kc := FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) J
    let D₀ := ∑ v∈J,density Q r v
    let Z₀ := observed (Z Q r s)
    let U := fun x => ∑ v∈J,observed (fun c => RetimedWideOctaveProxyCm.proxy N n e
      (FifthSourceUnit.step Q r v).natAbs (AuxiliaryPointDensity.radius d N q Q r v) o.ask
      (FifthChildPointCase.value q Q r (f Q r) v c)) x
    have μcap : D₀≤b*(J.card:ℝ) := by
      have a := sum_le_sum (s:=J) (fun v hv=>envelope Q hQ r hr s adm v hv)
      simpa only [D₀,sum_const,nsmul_eq_mul,mul_comm (J.card:ℝ)] using a
    have μ0 : 0≤D₀ := sum_nonneg (fun _ _=>refNonneg _ _ _)
    have closeBound : (∑ vw∈Kc,density Q r vw.1*density Q r vw.2)≤b^2*closeCount Q (r,s) := by
      have t := sum_le_sum (s:=Kc) (g:=fun _=>b^2) (fun vw hvw => by
        obtain ⟨hv,hw⟩ := mem_product.mp (mem_filter.mp hvw).1
        exact (mul_le_mul (envelope Q hQ r hr s adm _ hv) (envelope Q hQ r hr s adm _ hw)
          (refNonneg _ _ _) bpos.le).trans_eq (by ring))
      have eq : Kc=FifthOwnFieldCount.closePairs N J := by
        unfold Kc FifthChildSlopeGrid.pairSet FifthOwnFieldCount.closePairs
        exact Finset.filter_congr (fun _ _=>Iff.rfl)
      rw [sum_const,nsmul_eq_mul,eq,mul_comm] at t
      rw [eq]; exact t
    have physical : E (fun x=>(Z₀ x)^2)=
        finite (Q:=Q) (r:=r) N (f Q r) s (fun c=>(Z Q r s c)^2) := by
      simp only [E,expectation,Z₀,observed,Option.elim,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
    rw [←physical]
    by_cases enough : 2≤J.card
    · have nonempty : J.Nonempty := Finset.card_pos.mp (by omega)
      have other (v : ℕ×ℕ) (hv : v∈J) : ∃ u∈J,v≠u := by
        have pos : 0<(J.erase v).card := by rw [card_erase_of_mem hv]; omega
        obtain ⟨u,hu⟩ := card_pos.mp pos
        exact ⟨u,mem_of_mem_erase hu,(ne_of_mem_erase hu).symm⟩
      have k2 : 2≤OriginalMainProxyConcentration.order N := by
        have h : (2:ℝ)≤1000*B N := by linarith only [sched.2.2.2.2.1]
        exact_mod_cast h.trans (Nat.le_ceil _)
      obtain ⟨_,Dpos,prx⟩ := proxy n q p y Q r e₀ P deg pp (Or.inr ⟨pr,q2⟩) qcap hQ hr
        logs exponent lower upper F base s (Or.inr adm) 2 k2 nonempty
      have rbd := residue n q p y Q r e₀ P deg pp tag (Or.inr ⟨pr,q2⟩) qcap rough logs exponent
        lower upper F mon irr degreeF base hQ hr s (Or.inr adm) other
      change 0<D₀ at Dpos
      change E (fun x=>|U x/D₀-1|^2)≤3*(error N)^2 at prx
      have err0 : 0≤error N := rpow_nonneg (zero_le_one.trans geo.1) _
      have err1 : error N≤1 := by linarith only [proxyPrice.2.1]
      have err2 : 3*(error N)^2≤1 := by
        have small := mul_le_of_le_one_right err0 err1
        rw [←pow_two] at small
        linarith only [small,proxyPrice.2.1]
      have u2 : E (fun x=>(U x)^2)≤4*D₀^2 := by
        have per (x) : (U x)^2≤2*D₀^2*|U x/D₀-1|^2+2*D₀^2 := by
          rw [sq_abs,show U x/D₀-1=(U x-D₀)/D₀ by rw [sub_div,div_self Dpos.ne'],div_pow]
          have eq : 2*D₀^2*((U x-D₀)^2/D₀^2)=2*(U x-D₀)^2 := by field_simp [Dpos.ne']
          rw [eq]
          nlinarith only [sq_nonneg (U x-2*D₀)]
        have h := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) size (f Q r) s live per
        rw [AuxiliaryCompletedLaw.add,AuxiliaryCompletedLaw.scale,AuxiliaryCompletedLaw.constant] at h
        have h' := mul_le_mul_of_nonneg_left (prx.trans err2) (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg D₀))
        exact h.trans ((add_le_add h' le_rfl).trans_eq (by ring))
      have split (x) : (Z₀ x)^2≤2*(Z₀ x-U x)^2+2*(U x)^2 := by
        nlinarith only [sq_nonneg (Z₀ x-2*U x)]
      have joined := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) size (f Q r) s live split
      rw [AuxiliaryCompletedLaw.add,AuxiliaryCompletedLaw.scale,AuxiliaryCompletedLaw.scale] at joined
      change E (fun x=>(Z₀ x-U x)^2)≤RetimedWideResidualRateCm.diag N*D₀+
        RetimedWideResidualRateCm.near N*(∑ vw∈Kc,density Q r vw.1*density Q r vw.2)+
        LateAuxiliaryResidualSquare.separatedCost N*D₀^2 at rbd
      have μSquare := pow_le_pow_left₀ μ0 μcap 2
      have d := mul_le_mul_of_nonneg_left μcap poly.1
      have c := mul_le_mul_of_nonneg_left closeBound poly.2.2.1
      have ff := mul_le_mul_of_nonneg_left μSquare far0
      have up := add_le_add (mul_le_mul_of_nonneg_left (rbd.trans (add_le_add (add_le_add d c) ff)) (by norm_num : (0:ℝ)≤2))
        (mul_le_mul_of_nonneg_left (u2.trans (mul_le_mul_of_nonneg_left μSquare (by norm_num))) (by norm_num : (0:ℝ)≤2))
      have budget := joined.trans up
      have charge : 2*(RetimedWideResidualRateCm.diag N*(b*(J.card:ℝ))+
          RetimedWideResidualRateCm.near N*(b^2*closeCount Q (r,s))+
          LateAuxiliaryResidualSquare.separatedCost N*(b*(J.card:ℝ))^2)+2*(4*(b*(J.card:ℝ))^2) =
          2*(RetimedWideResidualRateCm.diag N*b*number Q (r,s)+
          RetimedWideResidualRateCm.near N*b^2*closeCount Q (r,s)+
          (LateAuxiliaryResidualSquare.separatedCost N+4)*b^2*(number Q (r,s))^2) := by
        dsimp only [number,AuxiliaryOriginalMoment.count,J,S]
        ring
      exact (budget.trans_eq charge).trans (le_add_of_nonneg_left zero_le_one)
    · have small : (J.card:ℝ)≤1 := by exact_mod_cast (show J.card≤1 by omega)
      have per (x) : (Z₀ x)^2≤1 := by
        cases x with
        | none => simp [Z₀,observed]
        | some c =>
          have a0 : 0≤Z Q r s c := sum_nonneg (fun _ _=>((test o.ask).unit _).1)
          have a1 : Z Q r s c≤1 := (sum_le_sum (fun _ _=>((test o.ask).unit _).2)).trans
            (by simpa only [sum_const,nsmul_eq_mul,mul_one] using small)
          simpa only [one_pow,Z₀,observed,Option.elim] using pow_le_pow_left₀ a0 a1 2
      have h := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) size (f Q r) s live per
      rw [AuxiliaryCompletedLaw.constant] at h
      exact h.trans (le_add_of_nonneg_right (by
        have p : 0≤RetimedWideResidualRateCm.diag N := poly.1
        have n : 0≤RetimedWideResidualRateCm.near N := poly.2.2.1
        have c : 0≤closeCount Q (r,s) := Nat.cast_nonneg _
        have t : 0≤number Q (r,s) := Nat.cast_nonneg _
        positivity))
  let cost := fun Q t=>1+2*(RetimedWideResidualRateCm.diag N*b*number Q t+
    RetimedWideResidualRateCm.near N*b^2*closeCount Q t+
    (LateAuxiliaryResidualSquare.separatedCost N+4)*b^2*(number Q t)^2)
  have sum := avgMono (q:=q) (M:=M) localBound
  have costBound : avg q M cost≤445*(b*m)^2 := by
    unfold cost
    rw [avgAdd,avgScale,avgAdd,avgAdd,avgScale,avgScale,avgScale]
    have c0 : 0≤RetimedWideResidualRateCm.diag N*b := mul_nonneg poly.1 bpos.le
    have c1 : 0≤RetimedWideResidualRateCm.near N*b^2 := mul_nonneg poly.2.2.1 (sq_nonneg _)
    have c2 : 0≤(LateAuxiliaryResidualSquare.separatedCost N+4)*b^2 :=
      mul_nonneg (add_nonneg far0 (by norm_num)) (sq_nonneg _)
    have a0 := mul_le_mul_of_nonneg_left r1 c0
    have a1 := mul_le_mul_of_nonneg_left cl c1
    have a2 := mul_le_mul_of_nonneg_left r2 c2
    have norm0 : RetimedWideResidualRateCm.diag N*b*(21*m)≤21*(b*m)^2 := by
      calc
        _ = RetimedWideResidualRateCm.diag N*(b*(21*m)) := by ring
        _ ≤ (b*m)*(b*(21*m)) := mul_le_mul_of_nonneg_right priceD (by positivity)
        _ = _ := by ring
    have norm1 : RetimedWideResidualRateCm.near N*b^2*(C*m^2/(mesh N:ℝ))≤(b*m)^2 := by
      calc
        _ = (RetimedWideResidualRateCm.near N*(C/(mesh N:ℝ)))*(b*m)^2 := by ring
        _ ≤ 1*(b*m)^2 := mul_le_mul_of_nonneg_right priceN (sq_nonneg _)
        _ = _ := one_mul _
    have norm2 : (LateAuxiliaryResidualSquare.separatedCost N+4)*b^2*(40*m^2)≤200*(b*m)^2 := by
      have h := mul_le_mul_of_nonneg_right (show LateAuxiliaryResidualSquare.separatedCost N+4≤5 by linarith only [priceF])
        (by positivity : 0≤b^2*(40*m^2))
      calc
        _ = (LateAuxiliaryResidualSquare.separatedCost N+4)*(b^2*(40*m^2)) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have unit := avgConst (q:=q) (by norm_num : (0:ℝ)≤1) env
    have one : 1≤(b*m)^2 := one_le_pow₀ Vone
    linarith only [unit,a0.trans norm0,a1.trans norm1,a2.trans norm2,one]
  change markedMean u M f (fun Q r (s : ZMod q) xs => (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2)≤_
  rw [←AuxiliaryPrintedNativeMoments.markedTape large f (fun Q r s c=>(Z Q r s c)^2) positive]
  have weighted := avgMono (q:=q) (M:=M)
    (f:=fun Q t=>w Q t*finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun c=>(Z Q t.1 t.2 c)^2))
    (g:=fun Q t=>3*cost Q t) (by
    intro Q hQ t ht
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have adm := (admissibleLabel (Or.inr pr) ht).resolve_left pr.ne_one
    have mp := positive Q hQ t.1 hr t.2 adm
    have root := transfer n q Q t.1 deg qcap (Or.inr ⟨pr,q2⟩) (f Q t.1) t.2
      (Or.inr adm) (fun _=>0) (by simp)
    have r0 : 0≤finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun c=>(Z Q t.1 t.2 c)^2) := by
      have c := AuxiliarySquareExpansion.mono (Q:=Q) (r:=t.1) size (f Q t.1) t.2 mp.le
        (fun c=>sq_nonneg (Z Q t.1 t.2 c))
      have eq := AuxiliaryCompletedLaw.finiteScale (Q:=Q) (r:=t.1) (N:=N) (f Q t.1) t.2 0 (fun _=>1)
      simp only [zero_mul] at eq
      rwa [eq] at c
    change w Q t * _≤_
    exact (mul_le_mul_of_nonneg_right root.2.1 r0).trans
      (mul_le_mul_of_nonneg_left (localBound Q hQ t ht) (by norm_num)))
  rw [avgScale] at weighted
  exact weighted.trans ((mul_le_mul_of_nonneg_left costBound (by norm_num)).trans
    (by nlinarith only [sq_nonneg (b*m)]))

end RetimedWideOctaveEnergyCm

#print axioms RetimedWideOctaveEnergyCm.marked
