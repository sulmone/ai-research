/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GActualBulkTail
public import Wave3GBulkBase
public import Wave3GBulkTags
public import Wave3GRationalGuardRate

@[expose] public section

noncomputable section
namespace Wave3GStage3Bulk

open Real Filter Finset Polynomial IntegerInputScales AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling FifthIncoming FifthIncomingPublic FifthChildRationalGrid
open CoefficientFibres FieldIncidences FiniteExpectation OriginalFieldLaw
open FifthOwnRationalPopulation (rootScale)
open FifthSourceIdealPair (multiplier)
open Wave3GPhysicalFibreTape (decode)
open scoped Classical Topology Polynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 16500

theorem alphabet_mono {κ a b : ℝ} (κp : 0<κ) (h : a≤b) (N : ℕ) :
    alphabet κ a N≤alphabet κ b N :=
  Nat.pow_le_pow_right (by decide) (Nat.ceil_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (time κ N))) κp.le))

theorem observation_eq {n Q r : ℕ} (f : Form (n+3)) (v : Point) (z : ℤ) :
    (fun xs =>
      (if xs=VectorCoefficientLaw.listed (decode (n+3) xs) then
        some (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v (decode (n+3) xs)) else none)=some z) =
    (fun xs =>
      if xs=VectorCoefficientLaw.listed (decode (n+3) xs) then
        Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v (decode (n+3) xs)=z else False) := by
  funext xs
  by_cases eq : xs=VectorCoefficientLaw.listed (decode (n+3) xs)
  · rw [ite_eq_left eq,ite_eq_left eq,Option.some.injEq]
  · rw [ite_eq_right eq,ite_eq_right eq]
    exact propext (iff_of_false (by intro h;cases h) id)

/-- A single rational guard constant pays averaging and supplies the
actual fixed-field reached-ancestor tail at the same Stage 3 scale. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {B margin : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin) (incoming : B ≤ s.pLo)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀(q : ℕ) [Fact q.Prime],
      let a := B-eta_copp
      let W := (s.pHi+B)/2
      let A := alphabet kappa_u W N
      let V := alphabet kappa_u B N
      let M := height kappa_u N
      let y := alphabet kappa_u s.pLo N
      let e := bits kappa_u a N
      let ε := min (margin/48) (1/100)
      let mR := childReference q y M V
      let j := ShortDescent.angleBins N
      let J := N.size^3
      let bad (Q r : ℕ) (label : ZMod q) := deficient q y M V Q r label ∨
        mR^2/(j:ℝ)^4<sumErrors C q y j M V Q r label ∨
        mR^2/(J:ℝ)^4<sumErrors C q y J M V Q r label
      2^e≤q → q≤alphabet kappa_u s.a1 N →
      markedMean q M (fun Q r label => if bad Q r label then 1 else 0)≤
        exp (-((2*B-s.a1-1/(3*kappa_u*s.pLo)-2*ε)*H N)) ∧
      ∀{n Q r : ℕ} {β : (ZMod 2)[X]} (bf : BaseFamily N (n+1) M β),
        β.Monic → Irreducible β → β.natDegree=n+3 →
        ActualFieldDegree.degree kappa_u N=n+3 → n+3≤N.size → ((n+3:ℕ):ℝ)≤2048*rootScale N →
        (∀p : ℕ,p.Prime → p≤y → ¬p∣N) → Q∈fieldPrimes M → r∈offsets M →
        ∀(label : ZMod q),admissible q Q r label → ¬bad Q r label →
        ∀(v : Point),0<v.2 → v.1.Coprime v.2 → v.2.Coprime q → multiplier Q r v≠0 →
        |(v.1:ℝ)/v.2|≤1 → (v.1≤A ∧ v.2≤A) → V≤2*v.2 → FieldIncidences.slope q v=label.val →
        ∀(c : Fin (n+3)→ℤ) (b : ℕ) (jp : 0<N.size),
        0<b → (b:ℝ)≤IntegerInputScales.B N → ‖coefficientVector c‖≤(noise N:ℝ)*(N.size:ℝ)^2 →
        let f := bf.form Q r
        let value₀ := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c
        q∣value₀.natAbs → 0<value₀.natAbs → value₀.natAbs≤N^3 →
        let tape := SharedRootDrawCm.coefficientLaw N (n+1) jp
        let obs := fun xs =>
          if xs=VectorCoefficientLaw.listed (decode (n+3) xs) then
            Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v (decode (n+3) xs)=value₀
          else False
        0<tape.prob obs ∧
        (conditioned tape obs).prob (fun xs => ∀w∈childBox q y M V Q r label,¬ScalarPopulations.hit (2^e) q
          (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w (decode (n+3) xs)).natAbs)≤1/(D N)^(6*b) := by
  let ε := min (margin/48) (1/100)
  let a := B-eta_copp
  have ep : 0<ε := lt_min (by positivity) (by norm_num)
  have eSmall : ε≤1/100 := min_le_right _ _
  have eM : ε ≤ margin/48 := min_le_left _ _
  obtain ⟨src,bulk⟩ := Wave3GPeelingRanges.peelingFits (ε:=ε) close Bcap mp.le
    (eSmall.trans (by norm_num)) incoming valid
  have κp := (by norm_num : (0:ℝ)<1).trans bulk.kappaLow
  have κ2 := bulk.kappaHigh
  have Bp := (by norm_num : (0:ℝ)<1/2).trans bulk.widthLow
  have B1 := Bcap.trans_lt (by norm_num : (24:ℝ)/25<1)
  have ap := (by norm_num : (0:ℝ)<1/2).trans bulk.cutoffLow
  have a1p := (by norm_num : (0:ℝ)<1/2).trans src.cutoffLow
  have valid' := valid
  obtain ⟨pl,ph,_,_,a1B,_,_,_,ss,_,_,_⟩ := valid'
  have pLo : (9/10:ℝ)<s.pLo := by linarith only [close,b_copp_bounds.1,incoming]
  have inv : 1/kappa_u<1 := (div_lt_one κp).mpr bulk.kappaLow
  have needed : 1/kappa_u/(3*s.pLo)<a := by
    apply (div_lt_iff₀ (mul_pos (by norm_num) pl)).mpr
    have pay := mul_lt_mul bulk.cutoffLow pLo.le (by norm_num : (0:ℝ)<9/10) ap.le
    change 1/kappa_u<a*(3*s.pLo)
    nlinarith only [inv,pay]
  have ulo : s.pLo/4096<1/kappa_u := by
    have stage := src.box
    change (s.pHi+B)/2<2*s.a1 at stage
    have invLower : (1/2:ℝ)<1/kappa_u := by
      apply (lt_div_iff₀ κp).mpr
      linarith only [κ2]
    linarith only [stage,ph,a1B,Bcap,Bp,invLower,mp]
  have uhi : 1/kappa_u<s.pLo := by
    have invUpper : 1/kappa_u<9/10 := by
      apply (div_lt_iff₀ κp).mpr
      linarith only [kappa_u_bounds.1]
    exact invUpper.trans pLo
  have frac : 1/kappa_u/(3*s.pLo)=1/(3*kappa_u*s.pLo) := by rw [div_div];congr 1;ring
  have massPos : 0<2*B-s.a1-1/kappa_u/(3*s.pLo)-ε := by
    rw [frac]
    have rl : 0≤(1/kappa_u+kappa_u*B)/(3*(B-eta_copp)) := div_nonneg
      (add_nonneg (one_div_nonneg.mpr κp.le) (mul_nonneg κp.le Bp.le)) (mul_nonneg (by norm_num) ap.le)
    linarith only [ss,rl,mp,eM]
  obtain ⟨C,C0,grid⟩ := Wave3GRationalGuardRate.actual_full rh grh κp Bp B1 pl ap a1p ep needed ulo uhi massPos
  refine ⟨C,C0,?_⟩
  filter_upwards [grid,Wave3GActualBulkTail.actual rh grh close Bcap mp incoming valid (6/a) C 2097153
      (by positivity) (by norm_num),Wave3GBulkBase.actual kappa_u B κp κ2 Bp,Wave3GBulkTags.actual κp ap]
    with N grid tail base tags
  intro q prime a' W A V M y e ε' mR j J bad qLo qHi
  have qV : q≤V := qHi.trans (alphabet_mono κp (by linarith only [a1B,mp]) N)
  obtain ⟨mLower,cell,badRate⟩ := grid q qLo qHi qV
  refine ⟨by simpa only [frac] using badRate,?_⟩
  intro n Q r β bf bm bi bd degree dim dCap rough hQ hr label hs good v vb vp vu vs strip vBox vWidth vl
    c b jp bp bMax central f value₀ active mP mN tape obs
  obtain ⟨all,upperCut,count⟩ := tags value₀.natAbs mP mN
  let upper := Wave3GBulkTags.upper (2^e) value₀.natAbs
  have gd : ¬deficient q y M V Q r label := fun l => good (Or.inl l)
  have guards (k : ℕ) (h : k=j ∨ k=J) : sumErrors C q y k M V Q r label≤ mR^2/(k:ℝ)^4 := by
    rcases h with rfl|rfl
    · exact le_of_not_gt (fun bad => good (Or.inr (Or.inl bad)))
    · exact le_of_not_gt (fun bad => good (Or.inr (Or.inr bad)))
  have bData := base bf bm bi bd degree hQ hr rough label
  exact tail f v vb vp vu vs strip vBox vWidth qLo qHi label vl hQ hr hs c upper b jp bp bMax
    degree dim dCap active central all upperCut count (by simpa only [frac] using mLower) gd
    (fun k hk i l _ _ => cell k hk Q hQ i l) guards
    (fun w hw => (bData w hw).1) (fun w hw => (bData w hw).2)

end Wave3GStage3Bulk

#print axioms Wave3GStage3Bulk.actual
