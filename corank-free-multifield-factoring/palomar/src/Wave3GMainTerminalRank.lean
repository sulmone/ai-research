/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTerminalLaw
public import Wave3GMainTerminalTape
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalRank

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales FifthIncoming FifthIncomingPublic
open AuxiliaryRationalReference (alphTop)
open Stage2PhysicalScales (pointConstant pointConstant_pos)
open FiniteExpectation OriginalFieldLaw
open FifthChildRationalPopulation (rawBox rankSpace)
open TenScreenSchedule Wave3GMainTerminalRoom
open scoped Classical Topology

open private degreeFits acceptedFloor from Wave3GTerminalLaw
set_option maxHeartbeats 3200000

/-- Uniform padded rank on a populated retained Main address,
with its exact finite marked coefficient law and physical guard. -/
theorem terminal_internal_rank (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} {R Z ε : ℝ} (lo : A_10≤(B:ℝ)) (hi : (B:ℝ)≤24/25) (rp : 0<R)
    (Zp : 0<Z) (room : Z<2*(B:ℝ)) (ep : 0<ε) (es : ε≤1/100)
    (primeRoom : 1/delta_10/(3*R)<(B:ℝ))
    (rateRoom : mainTerminalLoss (B:ℝ) R+2*ε<1) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    let δ := delta_10
    let M := height δ N
    let V := alphabet δ B N
    let y := alphabet δ R N
    (∀ ℓ : ℕ, ℓ.Prime → ℓ≤y → ¬ ℓ∣N) →
    ∀ (n q : ℕ) [Fact q.Prime], n+2=ActualFieldDegree.degree δ N →
    alphabet δ B N≤q → log (q:ℝ)≤Z*H N →
    ∀ (b : Polynomial (ZMod 2)), Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (base : BaseFamily N n M b), ∀ Q∈fieldPrimes M, ∀ r∈offsets M, IsUnit (Q:ZMod N) →
    ∀ s : ZMod q, admissible q Q r s → ∀ large : 64≤N.size,
    let S := AuxiliaryTaggedPoints.points q 1 y M V Q r s
    AuxiliaryTaggedPopulation.reference q 1 y M V/2≤(S.card:ℝ) →
    let f := base.form Q r
    let p := Wave3GMainTerminalTape.tape B N large (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    let pay := fun point : Option (ℕ×ℕ) => point.elim 0 (fun v =>
      if v∈S then p.mean (keep (PhysicalAcceptedMoments.accept (N:=N) Q r f)
        (DyadicSearchLaw.completed (fun a => ScalarPopulations.ordinary V
          (FifthChildPointCase.value q Q r f v a)))) else 0)
    (pointConstant/48)*exp (-((mainTerminalLoss (B:ℝ) R+2*ε)*H N)) ≤
      Wave3GTerminalRank.rankMean q M V Q r s pay := by
  let δ := delta_10
  have bp : (0:ℝ)<B := by linarith only [lo,show 0<A_10 by norm_num [A_10]]
  have dp : 0<δ := by norm_num [δ,delta_10]
  have du : δ<2 := by norm_num [δ,delta_10]
  let loss := mainTerminalLoss (B:ℝ) R
  let A := (1/δ+δ*B+mainNoiseRate)/(3*B)
  let L := 1/δ/(3*R)
  have lp : 0<L := by positivity
  have lossEq : loss = L+A := by
    unfold loss mainTerminalLoss L A
    rw [div_div,show δ*(3*R)=3*δ*R by ring]
  have ap : A+ε≤1 := by linarith only [show loss+2*ε<1 from rateRoom,lossEq,lp,ep]
  filter_upwards [
    Wave3GResidentMainPoint.finite_point rh grh lo hi Z ε Zp.le ep es,
    Wave3GTerminalRank.relative_reference rh dp bp rp bp ep primeRoom,
    Wave3GMainTerminalTape.guard B bp 2 (by norm_num) Z Zp.le,
    degreeFits dp du,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 16,
    (alphTop δ B dp bp).eventually_ge_atTop 3,
    (alphabetScale δ B dp bp).eventually (lt_mem_nhds (show Z/2<B by linarith only [room])),
    timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (-log (pointConstant/4))]
    with N hit ref guard fit big large width H0 suppress
  intro nz odd rough δ' M V y small n q _ degree qmin cap b irr mon bdeg base Q hQ r hr unit s adm largeN S good f p pay
  have qPr : q.Prime := Fact.out
  have q2 : 2<q := (by decide : 2<3).trans_le (large.trans qmin)
  have decFits : 16≤M*V := big.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qPr.pos
  have V0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have volume : 1≤(V:ℝ)^2/q := by
    apply (le_div_iff₀ q0).mpr
    rw [one_mul]
    apply (log_le_log_iff q0 (sq_pos_of_pos V0)).mp
    rw [log_pow, Nat.cast_ofNat]
    have w : Z/2*H N < log (V:ℝ) := (lt_div_iff₀ H0).mp width
    linarith only [w,cap]
  have lower := ref q qPr qmin
  have baseCount : (((V:ℝ)^2/q)*exp (-((L+ε)*H N)))/2≤(S.card:ℝ) :=
    (div_le_div_of_nonneg_right lower (by norm_num)).trans good
  have occupied : S.Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos.mp ((div_pos (mul_pos (div_pos (sq_pos_of_pos V0) q0) (exp_pos _))
      (by norm_num)).trans_le baseCount)
  obtain ⟨v,hv⟩ := occupied
  have sub : S⊆rawBox q M V Q r s := AuxiliaryRawRank.internalSubset s hQ hr
  have primitive (x : ℕ×ℕ) (hx : x∈S) : x.1.Coprime x.2 :=
    (FifthChildAlgebra.pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s
      (by decide : 0<1) hQ hr hx)).primitive
  let ranksN := rankSpace (rawBox q M V Q r s).card
  have rankUpper : (ranksN:ℝ)≤6*((V:ℝ)^2/q) := by
    have raw := AuxiliaryRawRank.rankBound qPr.pos s (sub hv) (primitive v hv)
    have c : (ranksN:ℝ)≤4*(((V^2/q:ℕ):ℝ))+2 := by exact_mod_cast raw
    have d : (((V^2/q:ℕ):ℝ))≤(V:ℝ)^2/q := by rw [←Nat.cast_pow]; exact Nat.cast_div_le
    linarith only [c,d,volume]
  have rankPos : 0<(ranksN:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have numeratorPrice : exp (-((L+ε)*H N))/12≤(S.card:ℝ)/ranksN := by
    apply (le_div_iff₀ rankPos).mpr
    calc
      _ ≤ (exp (-((L+ε)*H N))/12)*(6*((V:ℝ)^2/q)) :=
        mul_le_mul_of_nonneg_left rankUpper (by positivity)
      _ = (((V:ℝ)^2/q)*exp (-((L+ε)*H N)))/2 := by ring
      _ ≤ _ := baseCount
  let cut := (pointConstant/4)*exp (-((A+ε)*H N))
  let accepted := PhysicalAcceptedMoments.accept (N:=N) Q r f
  have reject : 1-p.prob accepted≤exp (-(2*H N)) :=
    guard odd rough (degree ▸ fit) base hQ hr unit q2 cap s adm largeN
  have halfGuard : exp (-(2*H N))≤cut := by
    have cp : 0<pointConstant/4 := div_pos pointConstant_pos (by norm_num)
    dsimp only [cut]
    rw [←exp_log cp,←exp_add]
    exact exp_le_exp.mpr (by
      have bound := mul_le_mul_of_nonneg_right ap H0.le
      linarith only [suppress,bound,one_mul (H N)])
  have point (w : ℕ×ℕ) (hw : w∈S) : cut≤pay (some w) := by
    have F := base.valid Q hQ r hr
    have c := AuxiliaryTaggedPoints.coprimeHeight s (by decide : 0<1) (Nat.coprime_one_right N) small hw
    have parity : IsCoprime (FieldIncidences.evaluation f w) (2:ℤ) :=
      FifthSourceUnit.binaryParity f w (primitive w hw) (by omega)
        (F.2.2.2.2.symm ▸ irr) (F.2.2.2.2.symm ▸ mon) (F.2.2.2.2.symm ▸ bdeg)
    have hh := hit n q 1 y Q r degree q2 (by decide) cap hQ hr s adm w hw c
      (base.c Q r) (base.e Q r) (degree ▸ F.1)
      (fun j hj hj' => F.2.1 j hj (degree.symm ▸ hj')) F.2.2.1 F.2.2.2.1 parity
    let obs := DyadicSearchLaw.completed (fun a => ScalarPopulations.ordinary V
      (FifthChildPointCase.value q Q r f w a))
    have mp : 0<OriginalSignedRootTape.finiteMass N.size (Wave3GPrivateTenMainInputs.sigma N B)
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :=
      (div_pos one_pos (by positivity : 0<4*(q:ℝ))).trans_le hh.1
    have mu := Wave3GMainTerminalTape.actual_mean B N largeN _ mp
      (fun a => ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f w a))
    change p.mean obs = _ at mu
    have lowerMean : 2*cut≤p.mean obs := by
      rw [mu]
      refine (le_of_eq ?_).trans hh.2
      dsimp only [cut,A]
      ring
    have loss := acceptedFloor p accepted obs (fun x _ => by
      unfold obs DyadicSearchLaw.completed
      split
      · dsimp only [ScalarPopulations.ordinary]
        split <;> norm_num
      · norm_num)
    change cut≤(if w∈S then p.mean (keep accepted obs) else 0)
    rw [ite_eq_left hw]
    linarith only [lowerMean,loss,reject,halfGuard]
  have nonneg (x : Option (ℕ×ℕ)) : 0≤pay x := by
    cases x with
    | none => exact le_rfl
    | some w =>
      dsimp only [pay, Option.elim]
      split
      · apply p.mean_nonneg
        intro x _
        unfold keep DyadicSearchLaw.completed
        split
        · split
          · dsimp only [ScalarPopulations.ordinary]
            split <;> norm_num
          · norm_num
        · norm_num
      · exact le_rfl
  have hitRank := Wave3GTerminalRank.decoded_floor s qPr.pos hQ hr decFits S sub cut pay nonneg point
  apply le_trans _ hitRank
  apply le_trans _ (mul_le_mul_of_nonneg_left numeratorPrice (by
    dsimp only [cut]
    exact mul_nonneg (div_pos pointConstant_pos (by norm_num)).le (exp_pos _).le))
  change (pointConstant/48)*exp (-((loss+2*ε)*H N)) ≤
    ((pointConstant/4)*exp (-((A+ε)*H N)))*(exp (-((L+ε)*H N))/12)
  rw [show -((loss+2*ε)*H N) = -((A+ε)*H N)+ -((L+ε)*H N) by rw [lossEq]; ring,exp_add]
  ring_nf
  exact le_rfl

end Wave3GMainTerminalRank

#print axioms Wave3GMainTerminalRank.terminal_internal_rank
