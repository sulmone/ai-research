/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkCandidate
public import Wave3GGuardedBulk
public import Wave3GAncestorFiniteDebit

@[expose] public section

noncomputable section
namespace Wave3GBulkFibreTail

open Real Finset Filter IntegerInputScales FiniteExpectation OriginalFieldLaw
open CoefficientFibres GaussianFibres FieldIncidences FifthIncoming FifthChildRationalGrid
open Wave3GAncestorLaw (evaluation evaluation_fibre)
open Wave3GPhysicalFibreTape (decode reaches)
open scoped Classical Topology
set_option maxHeartbeats 3400000
set_option maxRecDepth 17000

/-- The literal finite bulk search conditioned on the reached exact
ancestor. The raw Gaussian prices are mounted on that single tape,
and zero scores are identified with absence of an activated hit. -/
theorem actual (Cgrid Cref Cdiag Cnear Cfar ε : ℝ)
    (g0 : 0≤Cgrid) (a0 : 0≤Cdiag) (n0 : 0≤Cnear) (f0 : 0≤Cfar) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime] (f : Form (n+3)) (v : Point)
      (vb : 0<v.2) (vp : v.1.Coprime v.2) (_ : FifthSourceIdealPair.multiplier Q r v≠0)
      (c : Fin (n+3)→ℤ) (_ : 64≤N.size) (jp : 0<N.size) (_ : n+3≤N.size)
      (_ : ‖coefficientVector c‖≤(AuxiliaryPrintedScales.noise N:ℝ)*(N.size:ℝ)^2)
      (e y M V : ℕ) (_ : 0<V) (_ : Q∈fieldPrimes M) (_ : r∈offsets M)
      (s : ZMod q) (_ : admissible q Q r s)
      (b : ℕ),0<b → (b:ℝ)≤B N →
      ∀(P : Finset Point) (d : Point→ℝ) (u : Point→ℤ→ℝ)
        (bad : Point→(Fin (n+3)→ℤ)→Prop) (C mR : ℝ),
      let E := {z | evaluation (Q:=Q) (r:=r) f v z = evaluation (Q:=Q) (r:=r) f v c}
      let tape := SharedRootDrawCm.coefficientLaw N (n+1) jp
      let exactLaw := conditioned tape (reaches E)
      let j := ShortDescent.angleBins N
      let D' := D N
      let m := ∑i∈P,d i
      let ξ := exp (-(100*H N))
      let read (w : Point) (z : Fin (n+3)→ℤ) := Wave3GBulkCandidate.value (Q:=Q) (r:=r) f v w q c z
      let F (w : Point) (z : Fin (n+3)→ℤ) := (PhysicalPointTest.test (.ordinary (e:=e))).read (read w z).natAbs
      let U (w : Point) (z : Fin (n+3)→ℤ) := u w (read w z)
      let ideal := FibreWeights.conditioned (CoefficientLaw.raw (AuxiliaryPrintedScales.noise N:ℝ)) id E
      P⊆childBox q y M V Q r s → 0 ≤ mR → mR≤4*(P.card:ℝ) →
      (∀w∈P,Nonempty (Wave3GBulkCandidate.Site (Q:=Q) (r:=r) f v w q (2^e) N c vb vp)) →
      (∀i∈range j,∀k∈range j,
        cellReference q y j M V Q i k+cellAllowance C q j M V Q i
          (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤Cgrid*mR/(j:ℝ)^2) →
      sumErrors C q y j M V Q r s≤ mR^2/(j:ℝ)^4 →
      exp (ε*H N)≤ m →
      (∀i∈P,exp (-H N)≤d i ∧ d i≤1) →
      (∀i∈P,∀k∈P,d i≤D'^Cref*d k) →
      (∀i∈P,∀z,0≤U i z ∧ U i z≤exp (9000*L N)*d i) →
      (∀i∈P,∀z,|F i z-U i z|≤1) →
      (∀i∈P,∀z,¬bad i z → |U i z-d i|≤(OriginalMainProxyConcentration.error N/4)*d i) →
      (∀i∈P,exactLaw.prob (fun xs => bad i (decode (n+3) xs))≤53*exp (-OriginalMainScalarBad.rate N)) →
      (∀i∈P,|ideal (F i)|≤D'^Cdiag*d i) →
      (∀i∈P,∀k∈P,i≠k → FifthChildSlopeGrid.close j i k →
        |ideal (fun z => F i z*F k z)|≤D'^Cnear*(d i*d k)+3*ξ/4) →
      (∀i∈P,∀k∈P,i≠k → ¬FifthChildSlopeGrid.close j i k →
        |ideal (fun z => (F i z-U i z)*(F k z-U k z))|≤D'^(-8*B N+Cfar)*(d i*d k)) →
      0<tape.prob (reaches E) ∧
      exactLaw.prob (fun xs => ∀i∈P,¬ScalarPopulations.hit (2^e) q
        (evaluation (Q:=Q) (r:=r) f i (decode (n+3) xs)).natAbs)≤1/D'^(6*b) := by
  have diag0 : 0≤Cdiag+1 := add_nonneg a0 zero_le_one
  filter_upwards [Wave3GGuardedBulk.zero Cgrid Cref (Cdiag+1) Cnear Cfar ε g0 diag0 n0 f0 ep,
    Wave3GAncestorFiniteDebit.bound 102 (by norm_num),geometry,
    Dtop.eventually_ge_atTop 2,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1]
    with N tally finite geo D2 H1
  intro n q Q r prime f v vb vp vstep c large jp degree central e y M V vpV hQ hr s hs b bp bN
    P d u bad C mR E tape exactLaw j D' m ξ read F U ideal
    sub mR0 mRP sites cell grid mL ref uniform proxyBounds residual proxyGood badMass diag near far
  have finitePrice (test : (Fin (n+3)→ℤ)→ℝ) (B : ℝ) (unit : ∀z,|test z|≤1)
      (bound : |ideal test|≤B) :
      0<tape.prob (reaches E) ∧
      |exactLaw.mean (fun xs => test (decode (n+3) xs))|≤B+exp (-(102*H N)) :=
    finite f v c large jp degree central test B unit bound
  have tapeP : 0<tape.prob (reaches E) := (finitePrice (fun _ => 0) 0 (by norm_num) (by
    unfold ideal FibreWeights.conditioned
    have z : (fun x : Fin (n+3)→ℤ => CoefficientLaw.raw (AuxiliaryPrintedScales.noise N:ℝ) x *
        E.indicator (fun _ => (0:ℝ)) (id x))=0 := by
      funext x
      by_cases h : x∈E <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,h]
    rw [z,show tsum (0 : (Fin (n+3)→ℤ)→ℝ)=0 from tsum_zero,zero_div,abs_zero])).1
  have Dpos : 0<D' := zero_lt_one.trans_le geo.1
  have H0 := zero_le_one.trans H1
  have prec : exp (-(102*H N))≤ξ/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    rw [mul_comm,←exp_log (by norm_num : (0:ℝ)<4),←exp_add]
    apply exp_le_exp.mpr
    have l : log 4≤2 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    change log 4+ -(102*H N)≤ -(100*H N)
    linarith only [H1,l]
  have prec' : exp (-(102*H N))≤ξ := prec.trans (div_le_self (exp_pos _).le (by norm_num))
  have unitF (i : Point) (z : Fin (n+3)→ℤ) : 0≤F i z ∧ F i z≤1 := (PhysicalPointTest.test _).unit _
  have absF (i : Point) (z : Fin (n+3)→ℤ) : |F i z|≤1 := by
    rw [abs_of_nonneg (unitF i z).1];exact (unitF i z).2
  let fscore (i : Point) (xs : List (Option ℤ)) := F i (decode (n+3) xs)
  let uscore (i : Point) (xs : List (Option ℤ)) := U i (decode (n+3) xs)
  let bscore (i : Point) (xs : List (Option ℤ)) := bad i (decode (n+3) xs)
  have diag' (i : Point) (hi : i∈P) : exactLaw.mean (fscore i)≤D'^(Cdiag+1)*d i := by
    have r := (le_abs_self _).trans (finitePrice (F i) (D'^Cdiag*d i) (absF i) (diag i hi)).2
    have cap := (exp_le_exp.mpr (show -(100*H N)≤ -H N by linarith only [H0])).trans (ref i hi).1
    have di0 : 0≤d i := (exp_pos _).le.trans (ref i hi).1
    have Dpow : 1≤D'^Cdiag := one_le_rpow geo.1 a0
    have bigger : D'^Cdiag+1≤D'^(Cdiag+1) := by
      rw [rpow_add Dpos,rpow_one]
      nlinarith only [Dpow,mul_le_mul_of_nonneg_left D2 (rpow_nonneg Dpos.le Cdiag)]
    calc
      _ ≤ D'^Cdiag*d i+exp (-(102*H N)) := r
      _ ≤ (D'^Cdiag+1)*d i := by have h := (prec'.trans cap);nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right bigger di0
  have near' (i : Point) (hi : i∈P) (k : Point) (hk : k∈P) (ne : i≠k) (closePair : FifthChildSlopeGrid.close j i k) :
      exactLaw.mean (fun xs => fscore i xs*fscore k xs)≤D'^Cnear*(d i*d k)+ξ := by
    have unit (z : Fin (n+3)→ℤ) : |F i z*F k z|≤1 := by
      rw [abs_mul]
      exact (mul_le_mul (absF i z) (absF k z) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have r := (finitePrice (fun z => F i z*F k z) _ unit (near i hi k hk ne closePair)).2
    exact (le_abs_self _).trans (r.trans (by linarith only [prec]))
  have far' (i : Point) (hi : i∈P) (k : Point) (hk : k∈P) (ne : i≠k)
      (closePair : ¬FifthChildSlopeGrid.close j i k) :
      exactLaw.mean (fun xs => (fscore i xs-uscore i xs)*(fscore k xs-uscore k xs))≤
        D'^(-8*B N+Cfar)*(d i*d k)+ξ := by
    have unit (z : Fin (n+3)→ℤ) : |(F i z-U i z)*(F k z-U k z)|≤1 := by
      rw [abs_mul]
      exact (mul_le_mul (residual i hi z) (residual k hk z) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have r := (finitePrice (fun z => (F i z-U i z)*(F k z-U k z)) _ unit (far i hi k hk ne closePair)).2
    exact (le_abs_self _).trans (r.trans (add_le_add le_rfl prec'))
  have zero := tally exactLaw q y M V Q r vpV hQ hr s hs b bp bN P d fscore uscore bscore C mR
    sub mR0 mRP cell grid mL ref uniform (fun i hi xs _ => unitF i (decode (n+3) xs))
    (fun i hi xs _ => proxyBounds i hi _) (fun i hi xs _ h => proxyGood i hi _ h) badMass diag' near' far'
  refine ⟨tapeP,(exactLaw.prob_mono (fun xs hx no i hi => ?_)).trans zero⟩
  have hx' := hx
  change xs∈(conditioned tape (reaches E)).support at hx'
  rw [conditioned,dite_eq_left tapeP] at hx'
  have siteWord := (mem_filter.mp hx').2
  let z := decode (n+3) xs
  have zFixed : evaluation (Q:=Q) (r:=r) f v z=evaluation (Q:=Q) (r:=r) f v c := siteWord.2
  have zRead : Wave3GAncestorPlaneLaw.read (Wave3GPhysicalAxes.primitive v vb vp) z=
      Wave3GAncestorPlaneLaw.read (Wave3GPhysicalAxes.primitive v vb vp) c :=
    (evaluation_fibre f v vb vstep z c).mp zFixed
  obtain ⟨site⟩ := sites i hi
  have bridge := Wave3GBulkCandidate.score_hit f v i c vb vp site ⟨z,zRead⟩
  have bad : ¬0<fscore i xs := mt bridge.mpr (no i hi)
  exact le_antisymm (le_of_not_gt bad) (unitF i z).1

end Wave3GBulkFibreTail

#print axioms Wave3GBulkFibreTail.actual
