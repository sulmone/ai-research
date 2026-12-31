/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowNativeShellDebitCm
public import Wave3GSourceMean
public import Wave3GPhysicalSourceObs
public import Wave3GCentralFibreGuard
public import Wave3GSourceEighth
public import Wave3GGuardedRetention

@[expose] public section

noncomputable section
namespace NarrowNativeShellHitCm

open Real Filter Finset IntegerInputScales AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling FifthIncomingPublic FifthIncoming FifthChildAlgebra
open FiniteExpectation OriginalFieldLaw StrongConcentration Wave3GAnchorRetention
open Wave3GPhysicalSourceObs (observe ordinary)
open Wave3GCentralFibreGuard (central complete)
open Wave3GOneFieldHit (hitScore)
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

/-- Exclude the empty upper shell and keep the checked one-field hit
exponent. Charge the fully lower-smooth norm before amplification. -/
theorem actual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B margin cap a lowerRate : ℝ} {s : PeelingStepR}
    (a0 : 0<a) (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin)
    (incoming : B ≤ s.pLo) (cap0 : 0<cap) (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (room : lowerRate ≤ s.a1-margin/2) :
    ∀ᶠ N : ℕ in atTop,∀(jp : 0<N.size) (n y Q r : ℕ) (phase : ZMod 1)
      (points : Finset (ℕ×ℕ)) (c e : ℕ→ℤ) (eligible : Finset ℕ)
      (usable : (ℕ×ℕ)→ℕ→Prop) (miss : (ℕ×ℕ)→ℕ→List (Option ℤ)→Prop) (b : ℕ),
    0<b → (∀q∈eligible,exp (a*H N)≤(q:ℝ)) →
    let W := (s.pHi+B)/2
    let V := alphabet kappa_u W N
    let M := height kappa_u N
    let ε := min (margin/48) (1/20)
    n+2=ActualFieldDegree.degree kappa_u N → n+2≤N.size →
    Q∈fieldPrimes M → r∈offsets M →
    (∀v∈points,PointData 1 y M V Q r phase v) →
    2≤points.card →
    exp ((B-1/(3*kappa_u*s.pLo)-3*ε)*H N)≤(points.card:ℝ) →
    FifthBaseCenter.homogeneous c (ActualFieldDegree.degree kappa_u N) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤ActualFieldDegree.degree kappa_u N → |(c j:ℝ)|≤(Q:ℝ)/2) →
    (∀j,0≤e j ∧ e j≤1) →
    let f := FifthSourcePairCase.fixed n Q r c e
    (∀v∈points,IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v)) →
    let p := SharedRootDrawCm.coefficientLaw N n jp
    let cut := alphabet kappa_u s.a1 N
    let obs := observe (Q:=Q) (r:=r) f
    let tags := fun (_ : ℕ×ℕ) z => Wave3GPhysicalSourceObs.tags eligible z
    let src := fun (_ : ℕ×ℕ) => ordinary cut
    let grd := fun v z => ∀q∈tags v z,usable v q
    let near := fun v z => ∃xs∈p.support,obs v xs=z ∧ central N (n+2) xs
    let raw := total points (hitScore cut Q r f)
    let Zg := total points (rawBit obs (fun v z => src v z ∧ grd v z))
    let hasTag := fun v z => (tags v z).Nonempty
    let clean := total points (cleanBit obs (fun v z => src v z ∧ (grd v z ∧ (hasTag v z ∧ near v z))) tags miss)
    NarrowNonemptyShellDebit.shell (alphabet kappa_u lowerRate N) cut ⊆ eligible →
    (∀v∈points,∀xs∈p.support,∀z : ℤ,obs v xs=some z → z.natAbs≤N^3) →
    (∀v∈points,∀z∈p.support.image (obs v),0<p.prob (fun xs => obs v xs=z) →
      src v z → grd v z → near v z → ∀q∈tags v z,
      (conditioned p (fun xs => obs v xs=z)).prob (miss v q)≤1/(D N)^(6*b)) →
    p.mean (fun xs => raw xs-Zg xs)≤p.mean raw/4 →
    exp (-((eta_copp-margin/2)*H N))≤p.prob (fun xs => 0<clean xs) := by
  let W := (s.pHi+B)/2
  let ε := min (margin/48) (1/20)
  let u := 1/(3*kappa_u*s.pLo)
  let L := (1/kappa_u+kappa_u*W)/(3*s.a1)
  have ep : 0<ε := lt_min (by positivity) (by norm_num)
  have eCap : ε≤1/20 := min_le_right _ _
  obtain ⟨srcFits,_⟩ := Wave3GPeelingRanges.peelingFits close Bcap mp.le (eCap.trans (by norm_num)) incoming valid
  have κp := (by norm_num : (0:ℝ)<1).trans srcFits.kappaLow
  have Wp := (by norm_num : (0:ℝ)<1/2).trans srcFits.widthLow
  have W3 : W<3 := by
    have h := srcFits.box
    change W<2*s.a1 at h
    linarith only [h,srcFits.cutoffHigh]
  have rawExpense : -4≤(B-u-3*ε)-(L+3*ε) := by
    have vf := valid
    obtain ⟨p0,_,a0,lo,_,_,_,_,bulk,_,_,_⟩ := vf
    have z : 0≤(1/kappa_u+kappa_u*B)/(3*(B-eta_copp)) := by
      have B0 : 0≤B := by linarith only [close,b_copp_bounds.1]
      exact div_nonneg (add_nonneg (one_div_nonneg.mpr κp.le) (mul_nonneg κp.le B0))
        (mul_nonneg (by norm_num) a0.le)
    have rate := srcFits.rate
    change L+ε<1 at rate
    change 0 < B-eta_copp at a0
    linarith only [lo,bulk,z,rate,eCap,Bcap,a0,mp]
  filter_upwards [Wave3GSourceMean.mean_floor rh grh close Bcap mp incoming cap0 ep eCap valid,
    Wave3GOneFieldHit.one_field_source_hit rh grh close Bcap mp incoming cap0 valid,
    NarrowNativeShellDebitCm.mean rh grh close Bcap mp incoming cap0 valid room,
    Wave3GCentralFibreGuard.lost,Wave3GSourceEighth.actual a a0,
    (alphabetScale kappa_u W κp Wp).eventually (gt_mem_nhds W3),
    timeTop.eventually_ge_atTop 2] with N meanFloor hit shellMean centre eighth width H2
  intro jp n y Q r phase points c e eligible usable miss b bp qRange W' V M ε' degree dim hQ hr data two count
    anchor digits bits f unit p cut obs tags src grd near raw Zg hasTag clean covers heights tail rational
  have H0 := (by norm_num : (0:ℝ)≤2).trans H2
  have floor := meanFloor jp n y Q r phase points c e degree hQ hr data two count anchor digits bits unit
  have rawLower : exp (-(4*H N))≤p.mean raw :=
    (exp_le_exp.mpr (by simpa only [neg_mul] using mul_le_mul_of_nonneg_right rawExpense H0)).trans floor
  let candidate := fun v z => src v z ∧ (grd v z ∧ hasTag v z)
  let Zs := total points (rawBit obs candidate)
  let low := alphabet kappa_u lowerRate N
  have shellLost : p.mean (fun xs => Zg xs-Zs xs)≤p.mean raw/16 := by
    have estimate := shellMean jp n y Q r phase points c e degree hQ hr data two anchor digits bits unit
    refine (p.mono ?_).trans estimate
    intro xs _
    change total points (rawBit obs (fun v z=>src v z ∧ grd v z)) xs -
      total points (rawBit obs candidate) xs ≤ total points (hitScore low Q r f) xs
    simp only [total,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro v _
    rw [←Wave3GPhysicalSourceObs.source_bit low f v xs]
    by_cases full : src v (obs v xs) ∧ grd v (obs v xs)
    · by_cases tagged : hasTag v (obs v xs)
      · have picked : candidate v (obs v xs) := ⟨full.1,full.2,tagged⟩
        unfold rawBit
        rw [ite_eq_left full,ite_eq_left picked]
        split <;> norm_num
      · have absent : ¬candidate v (obs v xs) := fun h=>tagged h.2.2
        have hl : ordinary low (obs v xs) :=
          NarrowNonemptyShellDebit.lower_of_empty eligible covers full.1 tagged
        unfold rawBit
        rw [ite_eq_left full,ite_eq_right absent,ite_eq_left hl]
        norm_num
    · have absent : ¬candidate v (obs v xs) := fun h=>full ⟨h.1,h.2.1⟩
      unfold rawBit
      rw [ite_eq_right full,ite_eq_right absent]
      split <;> norm_num
  have full (v : ℕ×ℕ) (_ : v∈points) (xs : List (Option ℤ)) (_ : xs∈p.support) (hv : candidate v (obs v xs)) :
      complete (n+2) xs := by
    by_contra h
    have val : obs v xs=none := ite_eq_right h
    rw [show obs v xs=none from val] at hv
    exact hv.1
  have debit := centre n jp dim points obs candidate full
  let Zc := total points (rawBit obs (fun v z => src v z ∧ (grd v z ∧ (hasTag v z ∧ near v z))))
  have countUp : (points.card:ℝ)≤exp (8*H N) := by
    have sub : points⊆range (V+1) ×ˢ range (V+1) := by
      intro v hv
      have d := data v hv
      have b := denominatorLe d.denominator
      exact mem_product.mpr ⟨mem_range.mpr (d.below.trans_le b |>.trans (Nat.lt_succ_self _)),
        mem_range.mpr (b.trans_lt (Nat.lt_succ_self _))⟩
    have V1 : 1≤V := Nat.pow_pos (by decide)
    have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have upper : (V:ℝ)≤exp (3*H N) := (log_le_iff_le_exp Vp).mp ((div_lt_iff₀ (by linarith only [H2])).mp width).le
    have size : (points.card:ℝ)≤((V:ℝ)+1)^2 := by
      have z := card_le_card sub
      rw [card_product,card_range] at z
      exact_mod_cast (by simpa only [pow_two] using z : points.card≤(V+1)^2)
    have cost : ((V:ℝ)+1)^2≤4*exp (6*H N) := by
      have VOne : (1:ℝ)≤V := Nat.one_le_cast.mpr V1
      have big := pow_le_pow_left₀ (show 0≤(V:ℝ)+1 by positivity)
        (show (V:ℝ)+1≤2*exp (3*H N) by linarith only [upper,VOne]) 2
      have eq : (2*exp (3*H N))^2=4*exp (6*H N) := by
        rw [mul_pow,←exp_nat_mul]
        norm_num only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num]
        congr 2
        ring
      exact big.trans_eq eq
    refine size.trans (cost.trans ?_)
    rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_add,exp_le_exp]
    linarith only [H2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have tiny : (points.card:ℝ)*exp (-(100*H N))≤p.mean raw/16 := by
    apply (mul_le_mul_of_nonneg_right countUp (exp_pos _).le).trans
    rw [←exp_add]
    apply le_trans _ (div_le_div_of_nonneg_right rawLower (by norm_num))
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    calc
      _ = exp (log 16+(8*H N+ -(100*H N))) := by
        rw [exp_add (log 16) (8*H N+ -(100*H N)),exp_log (by norm_num : (0:ℝ)<16),mul_comm]
      _ ≤ _ := exp_le_exp.mpr (by linarith only [H2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)])
  have centralLost : p.mean (fun xs => Zs xs-Zc xs)≤p.mean raw/16 := by
    have h := debit.trans tiny
    simpa only [candidate,Zs,Zc,and_assoc] using h
  have rawEq : total points (rawBit obs src)=raw := by
    funext xs
    unfold raw
    apply sum_congr rfl
    intro i _
    exact Wave3GPhysicalSourceObs.source_bit cut f i xs
  have combined : p.mean (fun xs => raw xs-Zc xs)≤p.mean raw/4+p.mean raw/16+p.mean raw/16 := by
    have h := add_le_add (add_le_add rational shellLost) centralLost
    rw [←p.mean_add,←p.mean_add] at h
    have eq : p.mean (fun xs => raw xs-Zc xs)=
        p.mean (fun xs => (raw xs-Zg xs)+(Zg xs-Zs xs)+(Zs xs-Zc xs)) := by
      apply p.congr
      intro xs _
      ring
    exact eq.trans_le h
  have capTags (v : ℕ×ℕ) (hv : v∈points) (z : Option ℤ) (hz : z∈p.support.image (obs v))
      (hs : src v z) (_ : grd v z ∧ near v z) : ((tags v z).card:ℝ)*(1/(D N)^(6*b))≤1/8 := by
    cases z with
    | none => exact False.elim hs
    | some z =>
      obtain ⟨xs,hx,eq⟩ := mem_image.mp hz
      have z0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hs)
      exact eighth z.natAbs z0 (heights v hv xs hx z eq) (tags v (some z)) b bp
        (fun q hq => by
          obtain ⟨inQ,prime,dvd⟩ := Wave3GPhysicalSourceObs.tag_data eligible z q hq
          exact ⟨prime,dvd,qRange q inQ⟩)
  obtain ⟨bounds,lost⟩ := Wave3GGuardedRetention.debit p points obs src (fun v z => grd v z ∧ (hasTag v z ∧ near v z))
    tags miss (1/(D N)^(6*b)) (1/8) (by norm_num)
    (fun v hv z hz hs hg => by
      simp only [mem_image] at hz
      exact capTags v hv z (mem_image.mpr hz) hs ⟨hg.1,hg.2.2⟩)
    (fun v hv z hz mass hs hg => by
      simp only [mem_image] at hz
      exact tail v hv z (mem_image.mpr hz) mass hs hg.1 hg.2.2)
  rw [rawEq] at bounds lost
  have loss : p.mean (fun xs => raw xs-clean xs)≤p.mean raw/2 := by
    apply lost.trans
    linarith only [combined]
  exact hit jp n y Q r phase points c e clean degree hQ hr data two count anchor digits bits unit
    (fun xs hx => (bounds xs hx).1) (fun xs hx => (bounds xs hx).2) loss

end NarrowNativeShellHitCm

#print axioms NarrowNativeShellHitCm.actual
