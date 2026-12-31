/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTerminalRank
public import Link1PrintedGuard
public import PhysicalAuxiliaryCountLaw
import all PhysicalAuxiliaryCountLaw

@[expose] public section

noncomputable section
namespace Wave3GTerminalLaw

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales FifthIncoming FifthIncomingPublic
open AuxiliaryRationalReference (alphTop)
open Stage2PhysicalScales
open FiniteExpectation OriginalFieldLaw
open FifthChildRationalPopulation (rawBox rankSpace)
open scoped Classical Topology

set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

open FairStoppedSuffix.Reader in
theorem physical_rank_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {q M V Q r : ℕ} (s : ZMod q) (pay : Option (ℕ×ℕ)→ℝ) :
    (ReachedStripDigit.read rh grh s (size:=(rawBox q M V Q r s).card) rfl).mean
      (fun i => pay (PhysicalStripRank.decode q M V Q r s.val i.val)) =
      Wave3GTerminalRank.rankMean q M V Q r s pay := by
  rw [ReachedStripDigit.exact_read, SmallFactorFairBlocks.digit_mean, Fintype.card_fin]
  rfl

private theorem degreeFits {δ : ℝ} (dp : 0<δ) (du : δ<2) :
    ∀ᶠ N : ℕ in atTop, ActualFieldDegree.degree δ N≤N.size := by
  filter_upwards [PhysicalAuxiliaryBaseCenter.scales δ dp du,
    eventually_gt_atTop (0:ℕ)] with N h np
  have deg : 0 < ActualFieldDegree.degree δ N :=
    (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have heightLe : height δ N≤N := by
    apply Nat.floor_le_of_le
    have e : 1/(ActualFieldDegree.degree δ N:ℝ)≤1 :=
      (div_le_iff₀ (Nat.cast_pos.mpr deg)).2 (by simpa using (Nat.one_le_cast.mpr deg : (1:ℝ)≤_))
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr np) e
  by_contra! bad
  exact not_le_of_gt (Nat.lt_size_self N)
    ((Nat.pow_le_pow_right (by decide : 0<2) bad.le).trans (h.1.trans heightLe))

private theorem acceptedFloor {Ω : Type*} (p : Law Ω) (a : Ω→Prop)
    (pay : Ω→ℝ) (u : ∀ x∈p.support, pay x≤1) :
    p.mean pay - (1-p.prob a) ≤ p.mean (keep a pay) := by
  have comp := AcceptedCountTransfer.complement p a
  have bound : p.mean pay ≤ p.mean (keep a pay) + p.prob (fun x => ¬ a x) := by
    unfold Law.prob
    rw [←p.mean_add]
    apply p.mono
    intro x hx
    by_cases ax : a x <;> simp [keep, ax, u x hx]
  linarith only [bound,comp]

/-- The actual capped dyadic coefficient tape followed by one physical
rank has the terminal smooth-payoff exponent at a sufficiently
populated internal address. It includes the physical field guard. -/
theorem terminal_internal_rank (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B R Z ε : ℝ} (lo : 19/20≤B) (hi : B≤24/25) (rp : 0<R)
    (Zp : 0<Z) (room : Z<2*B) (ep : 0<ε) (es : ε≤1/20)
    (primeRoom : 1/degreeCoefficient B/(3*R)<B)
    (rateRoom : RelaxedAuxiliaryTree.auxTerminalLoss B R (degreeCoefficient B)+2*ε<1) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    let δ := degreeCoefficient B
    let M := height δ N
    let V := alphabet δ B N
    let y := alphabet δ R N
    (∀ ℓ : ℕ, ℓ.Prime → ℓ≤y → ¬ ℓ∣N) →
    ∀ (n q : ℕ) [Fact q.Prime], n+2=ActualFieldDegree.degree δ N →
    alphabet δ B N≤q → log (q:ℝ)≤Z*H N →
    ∀ (b : Polynomial (ZMod 2)), Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (base : BaseFamily N n M b), ∀ Q∈fieldPrimes M, ∀ r∈offsets M, IsUnit (Q:ZMod N) →
    ∀ s : ZMod q, admissible q Q r s → ∀ jp : 0<N.size,
    let S := AuxiliaryTaggedPoints.points q 1 y M V Q r s
    AuxiliaryTaggedPopulation.reference q 1 y M V/2≤(S.card:ℝ) →
    let f := base.form Q r
    let p := PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=r) N jp f s
    let pay := fun point : Option (ℕ×ℕ) => point.elim 0 (fun v =>
      if v∈S then p.mean (keep (PhysicalAcceptedMoments.accept (N:=N) Q r f)
        (DyadicSearchLaw.completed (fun a => ScalarPopulations.ordinary V
          (FifthChildPointCase.value q Q r f v a)))) else 0)
    (pointConstant/48)*exp (-((RelaxedAuxiliaryTree.auxTerminalLoss B R δ+2*ε)*H N)) ≤
      Wave3GTerminalRank.rankMean q M V Q r s pay := by
  let δ := degreeCoefficient B
  have bp : 0<B := by linarith only [lo]
  have dp : 0<δ := by unfold δ degreeCoefficient; positivity
  have du : δ<2 := by unfold δ degreeCoefficient; linarith only [hi]
  let loss := RelaxedAuxiliaryTree.auxTerminalLoss B R δ
  let A := (1/δ+δ*B)/(3*B)
  let L := 1/δ/(3*R)
  have lp : 0<L := by positivity
  have lossEq : loss = L+A := by
    unfold loss RelaxedAuxiliaryTree.auxTerminalLoss L A
    rw [div_div,show δ*(3*R)=3*δ*R by ring]
  have ap : A+ε≤1 := by linarith only [show loss+2*ε<1 from rateRoom,lossEq,lp,ep]
  filter_upwards [
    Stage2PhysicalScales.rooted_point_finite rh grh lo hi Z ε Zp.le ep es,
    Wave3GTerminalRank.relative_reference rh dp bp rp bp ep primeRoom,
    Link1PrintedGuard.rejection 2 Z (by norm_num) Zp.le,
    degreeFits dp du,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 16,
    (alphTop δ B dp bp).eventually_ge_atTop 3,
    (alphabetScale δ B dp bp).eventually (lt_mem_nhds (show Z/2<B by linarith only [room])),
    timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (-log (pointConstant/4))]
    with N hit ref guard fit big large width H0 suppress
  intro nz odd rough δ' M V y small n q _ degree qmin cap b irr mon bdeg base Q hQ r hr unit s adm jp S good f p pay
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
  have reject : 1-p.prob accepted≤exp (-(2*H N)) := by
    let g := FifthChildRootLaw.system f s q2 adm
    have gcap : log (g.index:ℝ)≤Z*H N := by
      rw [(FifthChildRootLaw.systemSize f s q2 adm).2]
      exact cap
    have lost := guard odd rough (degree ▸ fit) base hQ hr unit g
      (fun i => by change 0<1; decide) gcap jp
    unfold PhysicalAcceptedMoments.rootLaw at lost
    rw [FifthChildRootLaw.systemEvent f s q2 adm] at lost
    simpa only [p,accepted, PhysicalAuxiliaryCountLaw.tape, ite_eq_right qPr.ne_one] using lost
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
    have mp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=r) N f s := by
      rw [AuxiliarySquareExpansion.mass,ite_eq_right qPr.ne_one]
      exact (div_pos one_pos (by positivity : 0<4*(q:ℝ))).trans_le hh.1
    have mu := PhysicalAuxiliaryCountLaw.read N jp f s mp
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

end Wave3GTerminalLaw

#print axioms Wave3GTerminalLaw.physical_rank_mean
#print axioms Wave3GTerminalLaw.terminal_internal_rank
