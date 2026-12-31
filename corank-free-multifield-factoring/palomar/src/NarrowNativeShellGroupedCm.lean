/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPairSourcePopulation
public import Wave3GSelectedSourceAddress
public import NarrowNativeShellHitCm
public import Wave3GSelectedSourcePool
public import Wave3GStage3SourceTail
public import Wave3GSourceMultiplicityRate
public import Wave3GSourceBandSeparation
public import Wave3GPhysicalSourceCap

@[expose] public section

noncomputable section
namespace NarrowNativeShellGroupedCm

open Real Filter Finset Polynomial IntegerInputScales AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling FifthIncoming FifthIncomingPublic FifthChildRationalGrid FifthChildAlgebra
open FiniteExpectation OriginalFieldLaw StrongConcentration FieldIncidences Wave3GAnchorRetention
open Wave3GPhysicalFibreTape (decode)
open Wave3GCentralFibreGuard (central)
open Wave3GPhysicalSourceObs (observe ordinary)
open Wave3GOneFieldHit (hitScore)
open FifthOwnRationalPopulation (rootScale timeTop points badChance)
open scoped Classical Topology Polynomial
set_option maxHeartbeats 4700000
set_option maxRecDepth 18000

theorem selected (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B margin lowerRate : ℝ} {s : PeelingStepR} (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin)
    (incoming : B ≤ s.pLo) (gap : s.pHi-s.pLo+eta_copp≤3/10)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (room : lowerRate ≤ s.a1-margin/2) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀(pTag : ℕ),
      let a := B-eta_copp
      let W := (s.pHi+B)/2
      let V := alphabet kappa_u W N
      let M := height kappa_u N
      let y := alphabet kappa_u s.pLo N
      let j := ShortDescent.angleBins N
      let e := bits kappa_u a N
      let cut := alphabet kappa_u s.a1 N
      pTag.Prime → y≤pTag → pTag≤alphabet kappa_u s.pHi N →
      ∀{n : ℕ} {β : (ZMod 2)[X]} (bf : BaseFamily N (n+1) M β),
        β.Monic → Irreducible β → β.natDegree=n+3 →
        ActualFieldDegree.degree kappa_u N=n+3 → n+3≤N.size → ((n+3:ℕ):ℝ)≤2048*rootScale N →
        (∀p : ℕ,p.Prime → p≤y → ¬p∣N) → ¬pTag∣N →
        ∀(targets : Finset ℕ) (_ : ∀q∈targets,q.Prime),
        (∀q∈targets,2^e≤q ∧ q≤cut) →
        NarrowNonemptyShellDebit.shell (alphabet kappa_u lowerRate N) cut ⊆ targets →
        ∀(b : ℕ) (jp : 0<N.size),0<b → (b:ℝ)≤IntegerInputScales.B N →
        ∃env : 0<envSize M,
          let addr := PhysicalUnmarkedLaw.rational M env
          let p := SharedRootDrawCm.coefficientLaw N (n+1) jp
          let source (e : ℕ×ℕ) := points y M V pTag e.1 e.2
          let Vb := alphabet kappa_u B N
          let m (q : ℕ) := childReference q y M Vb
          let bad (q : ℕ) (Q r : ℕ) (label : ZMod q) := deficient q y M Vb Q r label ∨
            (m q)^2/(j:ℝ)^4<sumErrors C q y j M Vb Q r label ∨
            (m q)^2/((N.size^3:ℕ):ℝ)^4<sumErrors C q y (N.size^3) M Vb Q r label
          let clean (addr : ℕ×ℕ) :=
            let f := bf.form addr.1 addr.2
            let obs := observe (Q:=addr.1) (r:=addr.2) f
            let tags := fun (_ : Point) z => Wave3GPhysicalSourceObs.tags targets z
            let ready (v : Point) (z : Option ℤ) := ordinary cut z ∧
              ((∀q∈tags v z,¬bad q addr.1 addr.2 (FieldIncidences.slope q v)) ∧
                ((tags v z).Nonempty ∧ ∃xs∈p.support,obs v xs=z ∧ central N (n+3) xs))
            let miss (v : Point) (q : ℕ) (xs : List (Option ℤ)) :=
              ∀w∈childBox q y M Vb addr.1 addr.2 (FieldIncidences.slope q v),
              ¬ScalarPopulations.hit (2^e) q
                (Wave3GAncestorLaw.evaluation (Q:=addr.1) (r:=addr.2) f w (decode (n+3) xs)).natAbs
            total (source addr) (cleanBit obs ready tags miss)
          ∃ selected : ℕ×ℕ → Prop, (1/2:ℝ)≤addr.prob selected ∧
            ∀ z∈addr.support, selected z → exp (-((eta_copp-margin/2)*H N))≤p.prob (fun xs => 0<clean z xs) := by
  let a := B-eta_copp
  let W := (s.pHi+B)/2
  let ε := margin/48
  let t := 1/(3*(kappa_u*s.pLo))
  let L := (1/kappa_u+kappa_u*W)/(3*s.a1)
  have εp : 0<ε := by dsimp only [ε];positivity
  have fact := valid
  obtain ⟨pl,ph,ap,a1lo,a1hi,κp,_,_,_,_,_,_⟩ := fact
  have eta := eta_add_a
  have ηcap : eta_copp≤13/100 := by linarith only [eta,a_copp_bounds.1,b_copp_bounds.2]
  have mCap : margin≤13/200 := by change a+margin ≤ s.a1 at a1lo;dsimp only [a] at a1lo;linarith only [a1lo,a1hi,ηcap]
  have eSmall : 13*ε≤1/20 := by dsimp only [ε];linarith only [mCap]
  have e100 : ε≤1/100 := by dsimp only [ε];linarith only [mCap]
  have e20 : ε≤1/20 := e100.trans (by norm_num)
  have eMin100 : min (margin/48) (1/100)=ε := min_eq_left e100
  have eMin20 : min (margin/48) (1/20)=ε := min_eq_left e20
  obtain ⟨src,bulk⟩ := Wave3GPeelingRanges.peelingFits (ε:=ε) close Bcap mp.le
    (e20.trans (by norm_num)) incoming valid
  have κ2 := bulk.kappaHigh
  have Wp : 0<W := (by norm_num : (0:ℝ)<1/2).trans src.widthLow
  have a1p : 0<s.a1 := (by norm_num : (0:ℝ)<1/2).trans src.cutoffLow
  have pHip : 0<s.pHi := pl.trans ph
  have StepGap : s.a1<s.pLo := by linarith only [a1hi,mp,incoming]
  have WidthGap : s.a1<W := by dsimp only [W];linarith only [a1hi,mp,incoming,ph]
  have tCap : t<2/5 := by
    have pl9 : (9/10:ℝ)<s.pLo := by linarith only [close,b_copp_bounds.1,incoming]
    have one : 1≤kappa_u := bulk.kappaLow.le
    have pay := mul_le_mul_of_nonneg_right one pl.le
    dsimp only [t]
    apply (div_lt_iff₀ (by positivity : 0<3*(kappa_u*s.pLo))).mpr
    nlinarith only [pl9,pay]
  have guardRoom : 0<B-t-2*ε := by linarith only [close,b_copp_bounds.1,tCap,e20]
  let abel : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨C,C0,bulkTail⟩ := Wave3GStage3SourceTail.actual rh abel close Bcap mp incoming valid
  refine ⟨C,C0,?_⟩
  filter_upwards [bulkTail,Wave3GPairSourcePopulation.actual rh close Bcap mp incoming valid εp e20,
    Wave3GSourceMultiplicityRate.actual κp Wp pl ap εp,
    Wave3GSourceBandSeparation.actual κp a1p StepGap,Wave3GSourceBandSeparation.actual κp a1p WidthGap,
    AuxiliaryFieldGeometry.alphabetPower kappa_u kappa_u W (1/2) κp κp Wp (by norm_num),
    AuxiliaryFieldGeometry.alphabetPower kappa_u kappa_u s.pHi (1/2) κp κp pHip (by norm_num),
    AuxiliaryFieldGeometry.alphabetPower kappa_u kappa_u s.pLo (1/2) κp κp pl (by norm_num),
    (AuxiliaryFieldGeometry.heightTop kappa_u κp).eventually_ge_atTop 32,
    (AuxiliaryRationalReference.alphTop kappa_u a κp ap).eventually_ge_atTop 3,
    (alphabetScale kappa_u a κp ap).eventually (lt_mem_nhds (half_lt_self ap)),
    (alphabetScale kappa_u s.a1 κp a1p).eventually (gt_mem_nhds (lt_add_of_pos_right s.a1 εp)),
    Wave3GSourceMean.mean_floor rh grh close Bcap mp incoming a1p εp e20 valid,
    Wave3GSourcePointDebit.local_debit rh abel close Bcap mp incoming valid a1p εp e20,
    Wave3GPhysicalSourceCap.norm_cap κp κ2 Wp,
    Wave3GSelectedSourceAddress.actual (L:=L) valid gap eSmall,
    NarrowNativeShellHitCm.actual rh grh (half_pos ap) close Bcap mp incoming a1p valid room,
    timeTop.eventually_ge_atTop (50*log 16),
    timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log 4/(B-t-2*ε))]
    with N bulkTail population mult gapP gapV fitV fitP fitY M32 q3 qLog cutLog mean markedDebit norm select hit roomForAddresses Hp Hlarge
  intro pTag a' W' V M y j e cut pp plow phigh n β bf bm bi bd degree dim dCap rough noTag targets qPrime ranges completeShell b jp bp bN
  have degree' : n+1+2=ActualFieldDegree.degree kappa_u N := degree.symm
  let ports := fun (Q r : ℕ) => points y M V pTag Q r
  let good := fun (addr : ℕ×ℕ) => ¬FifthOwnRationalPopulation.bad j y M V pTag addr.1 addr.2
  obtain ⟨env,cardFloor,badChance⟩ := population pTag pp phigh
  refine ⟨env,?_⟩
  intro addr p S Vb m bad clean
  let U := fun _ : ℕ => 3*exp (-((L-2*ε)*H N))
  have Mpos : (0:ℝ)<M := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have M4 : (4:ℝ)≤M := Nat.cast_le.mpr ((by decide : 4≤32).trans M32)
  have halfM : (M:ℝ)^(1/2:ℝ)≤(M:ℝ)/2 := by
    rw [←sqrt_eq_rpow]
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right M4 Mpos.le]⟩
  have capM {z : ℕ} (h : (z:ℝ)≤(M:ℝ)^(1/2:ℝ)) : z≤3*M/4 := by
    have h' : 2*(z:ℝ)≤M := by linarith only [h,halfM]
    have g : 2*z≤M := by exact_mod_cast h'
    omega
  have pM : pTag≤3*M/4 := phigh.trans (capM fitP)
  have VM : V≤3*M/4 := capM fitV
  have ql (q : ℕ) (hq : q∈targets) : q<pTag := by
    have pq := (Nat.mul_le_mul_left 2 (ranges q hq).2).trans (gapP.trans plow)
    have qp := (qPrime q hq).pos
    omega
  have vu (q : ℕ) (hq : q∈targets) (Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
      (v : Point) (hv : v∈ports Q r) : v.2.Coprime q := by
    have gd := (Wave3GSourcePointDebit.taggedGeometry pp hQ hr hv).1
    obtain ⟨prime,large,_⟩ := denominatorData gd.denominator
    have qV := (Nat.mul_le_mul_left 2 (ranges q hq).2).trans gapV
    change 2*q≤V at qV
    have smallQ : q<v.2 := by omega
    exact prime.coprime_iff_not_dvd.mpr (fun dv => (not_le_of_gt smallQ) (Nat.le_of_dvd (qPrime q hq).pos dv))
  have pData (Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (v : Point) (hv : v∈ports Q r) :=
    (Wave3GSourcePointDebit.taggedGeometry pp hQ hr hv).1
  have baseUnit (Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
      (v : Point) (hv : v∈ports Q r) : IsCoprime (FieldIncidences.evaluation (bf.form Q r) v) (FifthSourceUnit.step Q r v) := by
    have gd := pData Q r hQ hr v hv
    obtain ⟨_,_,_,ev,red⟩ := bf.valid Q hQ r hr
    have bin : FifthWindowCase.baseForm 2 (bf.form Q r)=β := red
    have irr : Irreducible (FifthWindowCase.baseForm 2 (bf.form Q r)) := by rw [bin];exact bi
    have mono : (FifthWindowCase.baseForm 2 (bf.form Q r)).Monic := by rw [bin];exact bm
    have len : (FifthWindowCase.baseForm 2 (bf.form Q r)).natDegree=n+3 := by rw [bin];exact bd
    have odd := FifthSourceUnit.binaryParity (bf.form Q r) v gd.primitive (by omega) irr mono len
    obtain ⟨_,_,_,_,_,k,hk,heq⟩ := FifthOwnRationalPopulation.physical pp.pos hQ hr hv
    have sm := (tagData pp.pos hk).2.2.2.1
    have kUnit : N.Coprime k := by
      by_contra nc
      obtain ⟨l,lp,lN,lk⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
      exact rough l lp (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp sm l lp lk)) lN
    have pUnit := ((pp.coprime_iff_not_dvd.mpr noTag) : pTag.Coprime N).symm
    have height : FifthSourceIdealPair.rationalHeight Q r v=pTag*k := by
      change r*v.2-Q*v.1=pTag*k
      rw [←heq,Nat.add_sub_cancel_left]
    have cop : N.Coprime (FifthSourceIdealPair.rationalHeight Q r v) :=
      height.symm ▸ pUnit.mul_right kUnit
    exact (FifthChildPointCase.unitOfCoprimeHeight VM hQ 0 gd (bf.form Q r) cop ev odd).neg_right
  have bounds (Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
      (v : Point) (hv : v∈ports Q r) : v.1≤V ∧ v.2≤V := by
    have gh := pData Q r hQ hr v hv
    have bound := denominatorLe gh.denominator
    exact ⟨gh.below.le.trans bound,bound⟩
  have countTargets : (targets.card:ℝ)≤exp ((s.a1+ε)*H N) := by
    have sub : targets⊆Icc 1 cut := fun q hq =>
      mem_Icc.mpr ⟨(qPrime q hq).pos,(ranges q hq).2⟩
    have h := card_le_card sub
    rw [Nat.card_Icc] at h
    have card : targets.card≤cut := by omega
    have cutp : 0<(cut:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact (Nat.cast_le.mpr card).trans ((log_le_iff_le_exp cutp).mp ((div_lt_iff₀ Hp).mp cutLog).le)
  have qRange (q : ℕ) (hq : q∈targets) : exp ((a/2)*H N)≤(q:ℝ) := by
    have cap : 0<(alphabet kappa_u a N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have lo := ((lt_div_iff₀ Hp).mp qLog).le
    exact ((exp_le_exp.mpr lo).trans_eq (exp_log cap)).trans (Nat.cast_le.mpr (ranges q hq).1)
  have oneLocal (q : ℕ) (hq : q∈targets) (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (v : Point) (hv : v∈ports Q r) :
      let obs := observe (Q:=Q) (r:=r) (bf.form Q r) v
      p.prob (fun xs => ordinary cut (obs xs) ∧ q∈Wave3GPhysicalSourceObs.tags targets (obs xs) ∧
        bad q Q r (FieldIncidences.slope q v))≤
      U q/(q:ℝ)*(if admissible q Q r (FieldIncidences.slope q v) ∧ bad q Q r (FieldIncidences.slope q v)
        then 1 else 0) := by
    let _ : Fact q.Prime := ⟨qPrime q hq⟩
    have degq : 2<q := (by omega : 2<alphabet kappa_u a N).trans_le (ranges q hq).1
    obtain ⟨anchor,digits,bits,_,_⟩ := bf.valid Q hQ r hr
    have h := markedDebit jp (n+1) q (max pTag y) Q r v (bf.c Q r) (bf.e Q r) targets
      (bad q Q r (FieldIncidences.slope q v)) degree' degq (ranges q hq).2 (ranges q hq).2 hQ hr
      (pData Q r hQ hr v hv) (vu q hq Q r hQ hr v hv) (degree' ▸ anchor)
      (fun j hj bound => digits j hj (degree'.symm ▸ bound)) bits (baseUnit Q r hQ hr v hv)
    have eq : (3/(q:ℝ))*exp (-((L-2*ε)*H N))=U q/(q:ℝ) := by dsimp only [U];ring
    rw [←eq]
    by_cases hb : admissible q Q r (FieldIncidences.slope q v) ∧ bad q Q r (FieldIncidences.slope q v)
    · simpa only [L,W,BaseFamily.form,p,cut,ite_eq_left hb] using h
    · simpa only [L,W,BaseFamily.form,p,cut,ite_eq_right hb] using h
  have perPrice (q : ℕ) (hq : q∈targets) :
      let _ : NeZero q := ⟨(qPrime q hq).ne_zero⟩
      ((3*(2*(V*V/(pTag*q))+1):ℕ):ℝ)*U q*
        FifthChildRationalGrid.markedMean q M (fun Q r label => @ite ℝ (bad q Q r label) (Classical.propDecidable _) 1 0)≤
      (6*exp ((2*W-s.pLo-a+4*ε)*H N)+3)*
        (3*exp (-((L-2*ε)*H N)))*exp (-((2*B-s.a1-t-2*ε)*H N)) := by
    let _ : Fact q.Prime := ⟨qPrime q hq⟩
    let μ := FifthChildRationalGrid.markedMean q M (fun Q r label =>
      @ite ℝ (bad q Q r label) (Classical.propDecidable _) 1 0)
    have eqFun : (fun Q r label => if bad q Q r label then (1:ℝ) else 0) =
        (fun Q r label => @ite ℝ (bad q Q r label) (Classical.propDecidable _) 1 0) := by
      funext Q r label
      by_cases h : bad q Q r label <;> simp only [h,ite_true,ite_false]
    have est := (bulkTail q (ranges q hq).1 (ranges q hq).2).1
    have frac : 1/(3*kappa_u*s.pLo)=t := by dsimp only [t];ring
    have μcap : μ≤exp (-((2*B-s.a1-t-2*ε)*H N)) := by
      change FifthChildRationalGrid.markedMean q M (fun Q r label => if bad q Q r label then 1 else 0)≤_ at est
      rw [eqFun] at est
      simpa only [eMin100,frac] using est
    have μ0 : 0≤μ := by
      have h := markedMono q M (fun _ _ _ => 0) (fun Q r label => if bad q Q r label then 1 else 0)
        (by intro Q hQ r hr label hs;split <;> norm_num)
      rw [eqFun] at h
      unfold μ
      simpa only [FifthChildRationalGrid.markedMean,originalMean,ite_self,sum_const_zero,zero_div] using h
    have U0 : 0≤U q := by dsimp only [U];positivity
    have k0 : 0≤6*exp ((2*W-s.pLo-a+4*ε)*H N)+3 := by positivity
    have estCount := mult pTag q plow (ranges q hq).1
    exact mul_le_mul (mul_le_mul_of_nonneg_right estCount U0) μcap μ0 (mul_nonneg k0 U0)
  have addrData (z : ℕ×ℕ) (hz : z∈addr.support) : z.1∈fieldPrimes M ∧ z.2∈offsets M := mem_product.mp hz
  let raw (z : ℕ×ℕ) := total (ports z.1 z.2) (hitScore cut z.1 z.2 (bf.form z.1 z.2))
  let gated (z : ℕ×ℕ) := total (ports z.1 z.2)
    (rawBit (observe (Q:=z.1) (r:=z.2) (bf.form z.1 z.2))
      (fun v s' => ordinary cut s' ∧ ∀q∈Wave3GPhysicalSourceObs.tags targets s',
        ¬bad q z.1 z.2 (FieldIncidences.slope q v)))
  let selected (z : ℕ×ℕ) := good z ∧ p.mean (fun xs => raw z xs-gated z xs)≤p.mean (raw z)/4
  have fieldFloor (z : ℕ×ℕ) (hz : z∈addr.support) (zg : good z) :
      exp (((B-t-3*ε)-(L+3*ε))*H N)≤p.mean (raw z) := by
    obtain ⟨hQ,hr⟩ := addrData z hz
    obtain ⟨two,lo⟩ := cardFloor z.1 hQ z.2 hr zg
    obtain ⟨anchor,digits,bits,_,_⟩ := bf.valid z.1 hQ z.2 hr
    have frac : 1/(3*kappa_u*s.pLo)=t := by dsimp only [t];ring
    have m := mean jp (n+1) (max pTag y) z.1 z.2 0 (ports z.1 z.2) (bf.c z.1 z.2) (bf.e z.1 z.2)
        degree' hQ hr (pData z.1 z.2 hQ hr) two (by simpa only [frac] using lo)
        (degree' ▸ anchor) (fun j hj ht => digits j hj (degree'.symm ▸ ht)) bits (baseUnit z.1 z.2 hQ hr)
    simpa only [frac,L,W,raw,p,cut,BaseFamily.form] using m
  have selectedMass : addr.prob good-4*exp (-(H N/50))≤addr.prob selected := by
    apply select jp env pp pM ports bf.form targets qPrime bad U good (fun q hq => ⟨by positivity,ql q hq⟩)
    · intro q hq Q hQ r hr v hv
      have d := pData Q r hQ hr v hv
      have l := bounds Q r hQ hr v hv
      have den := (denominatorData d.denominator).2.1
      exact ⟨(Nat.zero_le _).trans_lt d.below,d.primitive,l.1,l.2,by omega,vu q hq Q r hQ hr v hv⟩
    · intro Q hQ r hr v hv
      exact (Wave3GSourcePointDebit.taggedGeometry pp hQ hr hv).2
    · exact countTargets
    · exact fieldFloor
    · intro q hq Q hQ r hr v hv
      have h := oneLocal q hq Q hQ r hr v hv
      by_cases hb : admissible q Q r (FieldIncidences.slope q v) ∧ bad q Q r (FieldIncidences.slope q v)
      · simpa only [p,ite_eq_left hb] using h
      · simpa only [p,ite_eq_right hb] using h
    · intro q hq
      simpa only [M,W,a,t,bad] using perPrice q hq
  have badSmall : FifthOwnRationalPopulation.badChance j y M V pTag≤1/4 := by
    have expense : log 4≤(B-t-2*ε)*H N := by
      simpa only [mul_comm (H N)] using (div_le_iff₀ guardRoom).mp Hlarge
    have tEq : 1/(3*kappa_u*s.pLo)=t := by dsimp only [t];ring
    rw [tEq] at badChance
    refine badChance.trans ((exp_le_exp.mpr (neg_le_neg expense)).trans_eq ?_)
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<4)]
    norm_num
  have goodMass : (3/4:ℝ)≤addr.prob good :=
    Wave3GSelectedSourcePool.good_mass env (fun Q r => FifthOwnRationalPopulation.bad j y M V pTag Q r) badSmall
  have loss : 4*exp (-(H N/50))≤1/4 := by
    have large : log 16≤H N/50 := by linarith only [roomForAddresses]
    calc
      _ ≤ 4*exp (-log 16) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg large)) (by norm_num)
      _ = _ := by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<16)];norm_num
  refine ⟨selected,by linarith only [selectedMass,goodMass,loss],?_⟩
  intro z hz sel
  obtain ⟨hQ,hr⟩ := addrData z hz
  obtain ⟨two,lo⟩ := cardFloor z.1 hQ z.2 hr sel.1
  obtain ⟨anchor,digits,bits,_,_⟩ := bf.valid z.1 hQ z.2 hr
  apply hit jp (n+1) (max pTag y) z.1 z.2 0 (ports z.1 z.2) (bf.c z.1 z.2) (bf.e z.1 z.2)
    targets (fun v q => ¬bad q z.1 z.2 (FieldIncidences.slope q v))
    (fun v q xs => ∀w∈childBox q y M Vb z.1 z.2 (FieldIncidences.slope q v),
      ¬ScalarPopulations.hit (2^e) q
        (Wave3GAncestorLaw.evaluation (Q:=z.1) (r:=z.2) (bf.form z.1 z.2) w (decode (n+3) xs)).natAbs)
    b bp qRange degree' dim hQ hr (pData z.1 z.2 hQ hr) two
  · simpa only [eMin20,t,mul_assoc] using lo
  · exact degree' ▸ anchor
  · exact fun i hi bound => digits i hi (degree'.symm ▸ bound)
  · exact bits
  · exact baseUnit z.1 z.2 hQ hr
  · exact completeShell
  · intro v hv xs hx k obs
    have l := bounds z.1 z.2 hQ hr v hv
    exact norm (n+1) degree' bf z.1 hQ z.2 hr jp xs hx v k l.1 l.2 obs
  · intro v hv value seen pos ordinary guarded known q active
    cases value with
    | none => exact False.elim ordinary
    | some k =>
      obtain ⟨inq,prime,marked⟩ := Wave3GPhysicalSourceObs.tag_data targets k q active
      let _ : Fact q.Prime := ⟨prime⟩
      obtain ⟨xs,hx,obs⟩ := mem_image.mp seen
      have k0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers ordinary)
      have l := bounds z.1 z.2 hQ hr v hv
      have kN := norm (n+1) degree' bf z.1 hQ z.2 hr jp xs hx v k l.1 l.2 obs
      exact (bulkTail q (ranges q inq).1 (ranges q inq).2).2 bf bm bi bd degree dim dCap
        rough hQ hr v (pData z.1 z.2 hQ hr v hv)
        (vu q inq z.1 z.2 hQ hr v hv) (guarded q active) (baseUnit z.1 z.2 hQ hr v hv)
        k b jp bp bN marked k0 kN known
  · exact sel.2

end NarrowNativeShellGroupedCm

#print axioms NarrowNativeShellGroupedCm.selected
