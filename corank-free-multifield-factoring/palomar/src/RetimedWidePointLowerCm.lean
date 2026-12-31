/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideScalarProgressionCm
public import RetimedWideRootTransferCm
public import LateAuxiliaryLowerScalar
import all LateAuxiliaryLowerScalar
import all AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Lift the ordinary retimed progression to the actual finite
coefficient reader on a tagged or marked rational site. -/
noncomputable section
namespace RetimedWidePointLowerCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (timeTop)
open FifthChildAlgebra AuxiliaryPrintedScales
open GaussianContent GaussianFibres ScalarConditioned
open RetimedWideGeometryCm (degreeRate)
open AuxiliaryFiniteTransfer (ideal finite)
open private scalarObservation scalarCoreLower from AuxiliaryPrintedNativeMoments
open scoped Classical Topology BigOperators

set_option maxRecDepth 28000
set_option maxHeartbeats 9600000

def massFloor : ℝ := exp (-(16*Real.pi))/8192

theorem mass_pos : 0 < massFloor := by unfold massFloor; positivity

theorem point (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B W Yc dc K ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (width : B ≤ W) (cut : B ≤ Yc) (cutDegree : 0 < dc) (cap : 0 ≤ K)
    (positive : 0 < ε) (small : ε ≤ 1/100)
    (uLower : (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Yc)
    (uUpper : (1/degreeRate B+degreeRate B*W)/Yc ≤ 72/25)
    (spectralMargin : (1+Yc)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y : ℕ, [NeZero q] →
    let d := degreeRate B
    let M := height d N
    let V := alphabet d W N
    let Y := alphabet dc Yc N
    n+2 = ActualFieldDegree.degree d N → 0 < p → N.Coprime p →
    (q=1 ∨ q.Prime ∧ 2<q) → log (q:ℝ) ≤ K*H N →
    (∀ l : ℕ, l.Prime → l ≤ y → ¬ l ∣ N) →
    ∀ (F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀ (base : BaseFamily N n M F), ∀ Q ∈ fieldPrimes M, ∀ r ∈ offsets M,
    ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) →
    ∀ v ∈ AuxiliaryTaggedPoints.points q p y M V Q r s,
    massFloor * exp (-(((1/d+d*W)/(3*Yc)+ε)*H N)) ≤
      finite (Q:=Q) (r:=r) N (base.form Q r) s
        (fun x => ScalarPopulations.ordinary Y (FifthChildPointCase.value q Q r (base.form Q r) v x)) := by
  let d := degreeRate B
  have Bp : 0 < B := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0 < d := by unfold d degreeRate; positivity
  have smallDegree : d < 2 := by dsimp only [d,degreeRate]; linarith only [hi]
  have wp := Bp.trans_le width
  have loss : (1/d+d*W)/(3*Yc)+ε ≤ 97/100 := by
    rw [show (1/d+d*W)/(3*Yc)=(1/d+d*W)/Yc/3 by ring]
    linarith only [uUpper,small]
  filter_upwards [RetimedWideScalarProgressionCm.at_site rh grh lo hi width cut cutDegree positive small uLower uUpper spectralMargin,
    RetimedWideScalarBoxCm.geometry lo hi width cut cutDegree uLower uUpper spectralMargin K,
    RetimedWideRootTransferCm.finite dp.le cap, RetimedWideRootTransferCm.guards dp.le cap,
    PhysicalAuxiliaryBaseCenter.center d dp smallDegree, LateAuxiliaryWeightedSieve.space d d W dp dp wp,
    PhysicalAuxiliaryLatticeTail.room d W dp wp, OriginalSignedRootTape.precisionRate 1 (by norm_num),
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    timeTop.eventually_ge_atTop (max 1 (-log massFloor)), geometry] with
    N progression shape transfer guards centers space room precision large Hlarge scales
  intro n q p y nonzero d' M V Y deg pp tag kind limit rough F mon irr degree base Q hQ r hr s admiss v hv
  let f := base.form Q r
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := AuxiliaryPointDensity.radius d N q Q r v
  let T := X/(8*(N.size:ℝ)^11)
  let σ := (noise N:ℝ)
  let τ := (v.1:ℝ)/v.2
  let S := FifthSourceIdealPair.scalarWidth n v σ
  let G := ScalarPopulations.ordinary Y
  let L := exp (-(((1/d+d*W)/(3*Yc)+ε)*H N))
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have qp := NeZero.pos q
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have lower : (M:ℝ)*(V:ℝ)/8 ≤ h := AuxiliaryOriginalPair.stepLower vv
  have upper : (h:ℝ) ≤ (M:ℝ)*(V:ℝ) := by exact_mod_cast stepBound vv
  obtain ⟨vL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have vU := denominatorLe vv.denominator
  have vp : 0<v.2 := (Nat.zero_le _).trans_lt vv.below
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have hR : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have sizeR : 0<(N.size:ℝ) := Nat.cast_pos.mpr (by omega)
  have H0 : 0 ≤ H N := zero_le_one.trans ((le_max_left _ _).trans Hlarge)
  have pOne : log (1:ℝ) ≤ K*H N := by rw [log_one]; positivity
  have t1' : τ≤1 := t1.trans (by norm_num)
  obtain ⟨_, Tp, _, _, _, _, _, _, _, long⟩ :=
    shape q h v.2 1 τ qp (by decide) hp lower upper vL vU t0 t1' limit (by simpa only [Nat.cast_one] using pOne)
  simp only [Nat.cast_one,div_one] at Tp long
  change 0 < T at Tp
  change 2 ≤ T/(h:ℝ) at long
  obtain ⟨_, size, qSize, _, _⟩ := guards q qp limit
  have bNoise : (v.2:ℝ) ≤ σ/(2*N.size) := by
    have V1 : (1:ℝ) ≤ V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have s6 : (2:ℝ) ≤ sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have vSquare : (v.2:ℝ) ≤ (V:ℝ)^2 := (Nat.cast_le.mpr vU).trans (le_self_pow₀ V1 (by decide))
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)*N.size)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right vSquare (by positivity)
      _ = (N.size:ℝ)*2*(V:ℝ)^2 := by ring
      _ ≤ (N.size:ℝ)*sqrt 6*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s6 sizeR.le) (sq_nonneg _)
      _ ≤ σ := room
  have fit := FifthOwnProxyLaw.kernelFactor (show 2000≤(N.size:ℝ) by exact_mod_cast large)
    (deg.symm ▸ size) (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) (Nat.cast_pos.mpr vp) bNoise
  obtain ⟨R,rq,rh0,rf,observation⟩ := scalarObservation (N:=N) f s vv kind admiss
  have rH : R.h.natAbs=h := by dsimp only [h]; rw [rh0,FifthSourceUnit.step,Int.natAbs_neg]
  have Xeq : X=8*(N.size:ℝ)^11*(S*(h:ℝ)/q) := by
    dsimp only [X,AuxiliaryPointDensity.radius,AuxiliaryPrintedEndpoint.outer,S,FifthSourceIdealPair.scalarWidth]
    rw [←deg,show n+2-1=n+1 by omega]
    ring
  have divWidth : FifthSourceIdealPair.dividedWidth R S=T := by
    unfold FifthSourceIdealPair.dividedWidth
    rw [rH,rq,Int.cast_natCast]
    dsimp only [T]
    rw [Xeq]
    field_simp [sizeR.ne']
  let c := FifthSourceIdealPair.center R
  obtain ⟨anchor,digits,bits,eval,poly⟩ := base.valid Q hQ r hr
  change FifthWindowCase.baseForm 2 f=F at poly
  have coprime : IsCoprime R.F R.h := by
    rw [rf,rh0]
    exact FifthChildPointCase.unitOfCoprimeHeight space.2 hQ s vv f
      (AuxiliaryTaggedPoints.coprimeHeight s pp tag rough hv) eval
      (FifthSourceUnit.binaryParity f v vv.primitive (by omega)
        (by rwa [poly]) (by rwa [poly]) (by rwa [poly]))
  have gcd : h.Coprime R.x₀.natAbs := by
    have unit := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit R coprime)
    simpa only [Nat.Coprime, rH, Int.gcd, Nat.gcd_comm] using unit
  have reflect : OriginalMainOrdinaryWindows.reflect c=1 ∨ OriginalMainOrdinaryWindows.reflect c = -1 := by
    unfold OriginalMainOrdinaryWindows.reflect
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have unit : (PhysicalCentralRows.residue (OriginalMainOrdinaryWindows.reflect c * R.x₀) h).Coprime h := by
    have u := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0) gcd rfl
      (OriginalMainOrdinaryWindows.reflect c) reflect
    exact (by simpa only [mul_zero,sub_zero,Nat.mul_one] using u : h.Coprime _).symm
  have center : |c|≤X/2 := by
    change |(R.F:ℝ)/(R.q:ℝ)|≤X/2
    rw [rq,rf,Int.cast_natCast]
    change |(FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) v:ℝ)/q|≤_
    rw [FifthSourcePairCase.evaluate,deg]
    exact centers q (max y p) V Q r (base.c Q r) (base.e Q r) s v qp hQ hr vv
      (by rwa [←deg]) (by rwa [←deg]) bits
  have core := progression q h v.2 1 τ c R.x₀ qp (by decide) hp lower upper vL vU t0 t1' limit
    (by simpa only [Nat.cast_one] using pOne) (by simpa only [Nat.cast_one,div_one,X,AuxiliaryPointDensity.radius] using center) unit
  simp only [Nat.cast_one,div_one] at core
  change (1/1024:ℝ)*L*(T/h) ≤ ∑ i ∈ GaussianSlice.window T h R.x₀ c 4,
    G (PhysicalCentralRows.physical R.x₀ h i).natAbs at core
  have flat := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) long).trans GaussianContent.flatTwo
  have sp : 1≤σ := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have range (k : ℕ) : 0≤G k ∧ G k≤1 := by unfold G ScalarPopulations.ordinary; split <;> norm_num
  have raw := scalarCoreLower R sp vp vv.primitive fit.1 fit.2 G range
  dsimp only at raw
  rw [divWidth,rH] at raw
  have exactLower :
      2*massFloor*L ≤ ideal (Q:=Q) (r:=r) N f s (fun x => G (FifthChildPointCase.value q Q r f v x)) := by
    rw [observation G]
    exact le_trans (b:=exp (-(16*Real.pi))*
      (∑ i ∈ GaussianSlice.window T h R.x₀ c 4, G (PhysicalCentralRows.physical R.x₀ h i).natAbs)/(4*(T/h))) (by
        have paid := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left core (exp_pos (-(16*Real.pi))).le)
          (mul_nonneg (by norm_num : (0:ℝ)≤4) (div_nonneg Tp.le hR.le))
        have equal : exp (-(16*Real.pi))*((1/1024:ℝ)*L*(T/h))/(4*(T/h))=2*massFloor*L := by
          unfold massFloor
          field_simp [Tp.ne',hR.ne']
          ring
        rw [←equal]
        exact paid) (raw Tp flat)
  have error := (transfer n q Q r deg limit kind f s admiss
    (fun x=>G (FifthChildPointCase.value q Q r f v x))
    (fun _=>by rw [abs_of_nonneg (range _).1]; exact (range _).2)).2.2
  have debt := precision q qp qSize (exp (-H N)) (by rw [neg_mul, one_mul])
  have B0 : 0≤IntegerInputScales.B N := by unfold IntegerInputScales.B; positivity
  have power := rpow_le_one_of_one_le_of_nonpos scales.1
    (show -8*IntegerInputScales.B N≤0 by linarith only [B0])
  have cost := debt.trans (mul_le_of_le_one_right (sq_nonneg _) power)
  have reserve : exp (-H N)^2 ≤ massFloor*L := by
    unfold L
    rw [sq, ←exp_add, ←exp_log mass_pos, ←exp_add, exp_le_exp]
    have enough : -log massFloor ≤ H N := (le_max_right _ _).trans Hlarge
    have a : -H N ≤ log massFloor := by linarith only [enough]
    have b : -H N ≤ -(((1/d+d*W)/(3*Yc)+ε)*H N) :=
      neg_le_neg ((mul_le_mul_of_nonneg_right loss H0).trans (by linarith only [H0]))
    exact add_le_add a b
  change massFloor*L ≤ _
  linarith only [exactLower, (abs_le.mp (error.trans cost)).1, reserve]

end RetimedWidePointLowerCm

#print axioms RetimedWidePointLowerCm.point
