/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideResidualBudgetCm
public import RetimedWideProxyMomentsCm
public import NativeMainEarlyIncomingProxy
public import RetimedWideReferenceSpreadCm
public import RetimedWideWeightedCloseCm
public import RetimedWideResidualRateCm
public import RetimedWideReferenceFloorCm
import all NativeMainEarlyIncomingProxy

@[expose] public section

/-! Both ordinary count deviations at the reached wide field, with
the recurrence seed obtained from the higher proxy moment. -/
noncomputable section
namespace RetimedWideOrdinaryTwoTailCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open AuxiliaryCompletedLaw (expectation observed)
open RetimedWideOrdinaryVarianceCm (rand)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open OriginalMainProxyConcentration (error order)
open scoped Classical BigOperators Topology

set_option maxRecDepth 21000
set_option maxHeartbeats 9000000

def bad (μ Z : ℝ) : ℝ := if μ/2 < |Z-μ| then 1 else 0

private theorem pointwise (μ p z : ℝ) (μp : 0<μ) (k : ℕ) :
    bad μ z≤(64:ℝ)^k*|p/μ-1|^k+(16/μ^2)*(z-p)^2 := by
  have q0 : 0≤(64:ℝ)^k*|p/μ-1|^k := by positivity
  have d0 : 0≤(16/μ^2)*(z-p)^2 := by positivity
  unfold bad
  by_cases h : μ/2 < |z-μ|
  · rw [ite_eq_left h]
    by_cases proxy : μ/4 ≤ |p-μ|
    · have e : 1≤64*|p/μ-1| := by
        rw [show p/μ-1=(p-μ)/μ by rw [sub_div,div_self μp.ne'],abs_div,abs_of_pos μp,←mul_div_assoc]
        apply (le_div_iff₀ μp).mpr
        linarith only [proxy,μp]
      have u := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) e k
      rw [one_pow,mul_pow] at u
      exact u.trans (le_add_of_nonneg_right d0)
    · have t := abs_sub_le z p μ
      have d : μ/4 ≤ |z-p| := by linarith only [t,h,lt_of_not_ge proxy]
      have sq := pow_le_pow_left₀ (div_nonneg μp.le (by norm_num : (0:ℝ)≤4)) d 2
      rw [sq_abs] at sq
      have b : 1≤(16/μ^2)*(z-p)^2 := by
        calc
          1 = (16/μ^2)*(μ/4)^2 := by field_simp [μp.ne']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)
      exact b.trans (le_add_of_nonneg_left q0)
  · rw [ite_eq_right h]
    exact add_nonneg q0 d0

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K η G : ℝ} (lo : 95/100≤β) (hi : β≤24/25)
    (geom : Window β W Yc) (cutDegree : 0<dc) (cut : 0≤K) (ηp : 0<η) (Gp : 0<G) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y Q r : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      n+2=degree d N → 0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ 2<q) →
      log (q:ℝ)≤K*H N → (∀ l : ℕ, l.Prime → l≤y → ¬l∣N) →
      ∀ F : Polynomial (ZMod 2), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : FifthIncomingPublic.BaseFamily N n M F), Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) →
      let S := AuxiliaryTaggedPoints.points q p y M V Q r s
      let f := base.form Q r
      let m := AuxiliaryTaggedPopulation.reference q p y M V
      exp ((1/2:ℝ)*H N)≤ m →
      exp ((numerator β W/(3*Yc)+G+2*η)*H N)≤ m →
      m/2≤S.card →
      RetimedWideGridProbabilityCm.bad p y (FifthOwnRationalPopulation.mesh N) M V Q (r,s)=0 →
      let a := fun v => ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊
        (FifthSourceUnit.step Q r v).natAbs
      let μ := ∑ v∈S,a v
      exp (G*H N)≤μ ∧ expectation (Q:=Q) (r:=r) N f s
        (fun x => bad μ (rand (Q:=Q) (r:=r) p (2^e) y M V f s x))≤51*(D N)^(-7*B N) := by
  let d := degreeRate β
  have dp : 0<d := by unfold d degreeRate; positivity
  filter_upwards [RetimedWideProxyMomentsCm.field rh grh lo hi geom cutDegree cut,
    RetimedWideResidualBudgetCm.field rh grh lo hi geom cutDegree cut,
    RetimedWideReferenceSpreadCm.actual rh lo hi geom cutDegree cut,
    RetimedWideReferenceFloorCm.sum (G:=G) rh lo geom cutDegree cut ηp,
    RetimedWideResidualRateCm.rate G Gp,FifthOwnRationalPopulation.meshRanges,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (2*log 4),
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,NativeMainEarlyIncomingProxy.prices] with
    N proxy residual spread ground pay meshInfo room size proxyPrice
  intro n q p y Q r d' M V e deg pp tag kind qcap rough F mon irr degreeF base hQ hr s adm
    S f m mL large many gridGood a A
  let E := expectation (Q:=Q) (r:=r) N f s
  let Z := rand (Q:=Q) (r:=r) p (2^e) y M V f s
  have qp : 0<q := kind.elim (fun eq => eq ▸ (by decide)) (fun pr => pr.1.pos)
  have vp : 0<V := Nat.pow_pos (by decide)
  have jp : 0<FifthOwnRationalPopulation.mesh N := (by decide : 0<2).trans_le meshInfo.1
  have m4 : 4≤ m := ((log_le_iff_le_exp (by norm_num : (0:ℝ)<4)).mp
    (by linarith only [room])).trans mL
  have S2 : 2≤S.card := by
    have v : (2:ℝ)≤S.card := by linarith only [m4,many]
    exact_mod_cast v
  have w0 (u : ℕ×ℕ) (_ : u∈S) : 0≤a u := refNonneg _ _ _
  have refRel := spread q p y Q r qp pp qcap hQ hr s
  have close := RetimedWideWeightedCloseCm.field pp vp hQ hr jp s a (exp (68*L N))
    (exp_pos _).le ((exp_pos _).trans_le mL) many gridGood w0 refRel
  have refFloor : exp (G*H N)≤A := ground q p y Q r qp pp qcap hQ hr s large many
  have rate := pay A _ refFloor close
  let U := fun x => ∑ v∈S,observed (fun c =>
    RetimedWideProxyPointCm.proxy d N e (FifthSourceUnit.step Q r v).natAbs
      (AuxiliaryPointDensity.radius d N q Q r v) (FifthChildPointCase.value q Q r f v c)) x
  let k := order N
  have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨mp,Apos,prox⟩ := proxy n q p y Q r deg pp kind qcap hQ hr F base s adm k le_rfl nonempty
  change 0<A at Apos
  have other (v : ℕ×ℕ) (hv : v∈S) : ∃ w∈S, v≠w := by
    have n : 0<(S.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp n
    exact ⟨w,mem_of_mem_erase hw,(ne_of_mem_erase hw).symm⟩
  have exactResidual := residual n q p y Q r deg pp tag kind qcap rough F mon irr degreeF base hQ hr s adm other
  let C := ∑ u∈FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S,a u.1*a u.2
  let charge := RetimedWideResidualRateCm.diag N*A+RetimedWideResidualRateCm.near N*C+
    LateAuxiliaryResidualSquare.separatedCost N*A^2
  change charge/A^2≤3*(D N)^(-7*B N) at rate
  change E (fun x => (Z x-U x)^2)≤charge at exactResidual
  have residBound := exactResidual.trans ((div_le_iff₀ (sq_pos_of_pos Apos)).mp rate)
  have mark := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) size f s mp (fun x=>pointwise A (U x) (Z x) Apos k)
  rw [AuxiliaryCompletedLaw.add,AuxiliaryCompletedLaw.scale,AuxiliaryCompletedLaw.scale] at mark
  change E (fun x => |U x/A-1|^k)≤3*(error N)^k at prox
  have c1 := mul_le_mul_of_nonneg_left prox (pow_nonneg (by norm_num : (0:ℝ)≤64) k)
  change (64:ℝ)^k*(2*(error N)^k)≤2*(D N)^(-7*B N) at proxyPrice
  have cap1 : (64:ℝ)^k*E (fun x => |U x/A-1|^k)≤3*(D N)^(-7*B N) := c1.trans (calc
    _ = (3/2:ℝ)*((64:ℝ)^k*(2*(error N)^k)) := by ring
    _ ≤ (3/2:ℝ)*(2*(D N)^(-7*B N)) := mul_le_mul_of_nonneg_left proxyPrice (by norm_num)
    _ = _ := by ring)
  have cap2 := mul_le_mul_of_nonneg_left residBound (div_nonneg (by norm_num : (0:ℝ)≤16) (sq_nonneg A))
  have eq : 16/A^2*(3*(D N)^(-7*B N)*A^2)=48*(D N)^(-7*B N) := by
    field_simp [Apos.ne']
    ring
  rw [eq] at cap2
  change E (fun x => bad A (Z x))≤64^k*E (fun x => |U x/A-1|^k)+
    (16/A^2)*E (fun x => (Z x-U x)^2) at mark
  exact ⟨refFloor,mark.trans ((add_le_add cap1 cap2).trans_eq (by ring))⟩

end RetimedWideOrdinaryTwoTailCm

#print axioms RetimedWideOrdinaryTwoTailCm.field
