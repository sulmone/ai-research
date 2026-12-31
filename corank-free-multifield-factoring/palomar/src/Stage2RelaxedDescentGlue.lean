/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PhysicalSmoothDensity
public import AuxiliaryExecutedFrame
public import RelaxedAuxiliaryTree
public import MultiFieldRationalLadder
import all PhysicalSmoothDensity
import all AuxiliaryExecutedFrame

@[expose] public section

/-! The terminal exponent and the two marginal prefix densities for Stage 2. -/
namespace Stage2RelaxedDescentGlue

open Filter RelaxedAuxiliaryTree

/-- Strict feasibility at the paper's optimizing degree. -/
theorem optimal_terminal_loss_lt_iff {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    auxTerminalLoss B R ((3 / 2) * B) < B ↔ 1 / B + 1 / R < (9 / 4) * B ^ 2 := by
  have h : (9 / 2 : ℝ) * B * (auxTerminalLoss B R ((3 / 2) * B) - B) =
      1 / B + 1 / R - (9 / 4) * B ^ 2 := by
    unfold auxTerminalLoss
    field_simp [hB.ne', hR.ne']
    ring
  have hp : 0 < (9 / 2 : ℝ) * B := by positivity
  constructor
  · intro hLoss
    have hneg := mul_neg_of_pos_of_neg hp (sub_neg.mpr hLoss)
    rwa [h, sub_neg] at hneg
  · intro hCut
    have hneg : (9 / 2 : ℝ) * B *
        (auxTerminalLoss B R ((3 / 2) * B) - B) < 0 := by
      rw [h]
      exact sub_neg.mpr hCut
    exact sub_neg.mp (neg_of_mul_neg_right hneg hp.le)

/-- Brown's relative prefix count, evaluated at a dyadic smoothness cutoff. -/
noncomputable def prefixDensity (u : ℝ) (e : ℕ) : ℝ :=
  let y : ℕ := 2 ^ e
  let x := Real.exp (u * Real.log y)
  SmoothRatios.Ψ y x / x

/-- The two marginal logarithmic errors add for the product law. Each marginal has
its own cutoff and height. -/
theorem product_prefix_density (rh : RiemannHypothesis) :
    ∃ U : ℝ, ∀ u v : ℝ, U ≤ u → U ≤ v →
      ∀ e f : ℕ, 64 ≤ e → 64 ≤ f →
        u ≤ Real.log ((2 ^ e : ℕ) : ℝ) → Real.log ((2 ^ e : ℕ) : ℝ) ≤ u ^ 4 →
        v ≤ Real.log ((2 ^ f : ℕ) : ℝ) → Real.log ((2 ^ f : ℕ) : ℝ) ≤ v ^ 4 →
        |Real.log (prefixDensity u e * prefixDensity v f) +
          (u * Real.log u + v * Real.log v)| ≤
          u * (530 + Real.log (TiltedPrimeBand.L u)) +
          v * (530 + Real.log (TiltedPrimeBand.L v)) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  refine ⟨max U 0, ?_⟩
  intro u v hu hv e f he hf huLo huHi hvLo hvHi
  have hu0 : 0 ≤ u := (le_max_right _ _).trans hu
  have hv0 : 0 ≤ v := (le_max_right _ _).trans hv
  have hPositive (w : ℝ) (k : ℕ) (hw : 0 ≤ w) (hwLo : w ≤ Real.log ((2 ^ k : ℕ) : ℝ)) :
      0 < prefixDensity w k :=
    div_pos (SmoothRatios.positive (Real.one_le_exp (mul_nonneg hw (hw.trans hwLo))))
      (Real.exp_pos _)
  have bu := hU _ ((le_max_left _ _).trans hu) e he huLo huHi
  have bv := hU _ ((le_max_left _ _).trans hv) f hf hvLo hvHi
  change |Real.log (prefixDensity u e) + u * Real.log u| ≤ _ at bu
  change |Real.log (prefixDensity v f) + v * Real.log v| ≤ _ at bv
  rw [Real.log_mul (hPositive u e hu0 huLo).ne' (hPositive v f hv0 hvLo).ne']
  rw [show Real.log (prefixDensity u e) + Real.log (prefixDensity v f) +
      (u * Real.log u + v * Real.log v) =
      (Real.log (prefixDensity u e) + u * Real.log u) +
        (Real.log (prefixDensity v f) + v * Real.log v) by ring]
  exact (abs_add_le _ _).trans (add_le_add bu bv)

/-- Brown's actual auxiliary population accepts the two cofactor reports at
separate cutoffs. This supplies the support map for a relaxed frame. -/
theorem relaxed_report_support {n Y R M V Q r : ℕ}
    (mode : AuxiliaryExecutedFrame.Mode) (F : FieldIncidences.Form n)
    (hMode : mode.valid R) (hr : 0 < r) {v : ℕ × ℕ}
    (hv : v ∈ mode.domain M V Q r) (hRaw : FifthPrintedGateWiring.rawChecks v)
    {rat alg : SmallPart.Factors}
    (hRat : FifthPrintedGateWiring.accepts R
      (AuxiliaryExecutedArguments.rational mode.tag Q r v) rat)
    (hAlg : FifthPrintedGateWiring.accepts Y
      (AuxiliaryExecutedArguments.algebraic mode.parent F v) alg) :
    v ∈ mode.ordinarySet F Y R M V Q r ∧
      SmoothIntervals.smooth R (AuxiliaryExecutedArguments.rational mode.tag Q r v) ∧
      SmoothIntervals.smooth Y (AuxiliaryExecutedArguments.algebraic mode.parent F v) := by
  have hR := AuxiliaryExecutedFrame.rationalSupport mode hMode hr hv hRaw hRat
  have hA := AuxiliaryExecutedFrame.algebraicSupport mode F hMode hR hAlg
  exact ⟨hA, AuxiliaryExecutedFrame.rationalSmooth mode hR,
    AuxiliaryExecutedFrame.algebraicSmooth mode F hA⟩

/-- The relaxed transaction runs the rational gate at R. The algebraic
child gate and the threshold for recursing on an algebraic child are
independent of R. -/
noncomputable def relaxedFrameCode (N R : ℕ) (row : AuxiliaryPrintedProfile.Row)
    (mode : AuxiliaryExecutedFrame.Mode) (Q r : ℕ) (D : Finset (ℕ × ℕ))
    {n : ℕ} (F : FieldIncidences.Form n) (fieldBad : ℤ) {C : Type}
    (descend : (q : ℕ) → ZMod q → C →
      MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word) :
    RoutedSourceTransaction.Code N mode.prime R (AuxiliaryPrintedProfile.childCap row N) D
      (AuxiliaryExecutedArguments.rational mode.tag Q r)
      (AuxiliaryExecutedArguments.algebraic mode.parent F) Unit
      (AuxiliaryExecutedGatePrice.Coins N R)
      (AuxiliaryExecutedGatePrice.Coins N (AuxiliaryPrintedProfile.childCap row N))
      (MainInternalChildLoop.Tape C (N.size + 1)) where
  rational _ v g := AuxiliaryExecutedGatePrice.report N R
    (AuxiliaryExecutedArguments.rational mode.tag Q r v) g
  algebraic _ v _ g := AuxiliaryExecutedGatePrice.report N (AuxiliaryPrintedProfile.childCap row N)
    (AuxiliaryExecutedArguments.algebraic mode.parent F v) g
  resume _ _ := ()
  cont _ v _ _ alg bits := MainInternalChildLoop.run
    (AuxiliaryExecutedFrame.dispatchChild descend v) (N.size + 1)
    (MainInternalChildLoop.ordered (AuxiliaryExecutedFrame.baseCap N) fieldBad alg.factors) bits ()

private theorem tagged_points_mono {q p y R M V Q r : ℕ} (s : ZMod q) (hy : y ≤ R) :
    AuxiliaryTaggedPoints.points q p y M V Q r s ⊆ AuxiliaryTaggedPoints.points q p R M V Q r s := by
  intro v hv
  obtain ⟨hBox, hNum, hEq, hSlope⟩ := Finset.mem_filter.mp hv
  obtain ⟨hWindow, hSmooth, hUnit⟩ := Finset.mem_filter.mp hNum
  have relaxed := Nat.mem_smoothNumbers'.mpr fun k hk hd =>
    ((Nat.mem_smoothNumbers'.mp hSmooth) k hk hd).trans_le (Nat.succ_le_succ hy)
  exact Finset.mem_filter.mpr ⟨hBox, Finset.mem_filter.mpr ⟨hWindow, relaxed, hUnit⟩, hEq, hSlope⟩

/-- Relaxing the rational cutoff in the actual joint population preserves
every old candidate while the algebraic cutoff stays fixed. -/
theorem relaxed_candidates_mono {n Y y R M V Q r : ℕ}
    (mode : AuxiliaryExecutedFrame.Mode) (F : FieldIncidences.Form n) (hy : y ≤ R) :
    mode.ordinarySet F Y y M V Q r ⊆ mode.ordinarySet F Y R M V Q r := by
  have candidate (p q t : ℕ) :
      FieldIncidences.candidates F (AuxiliaryActualIncidence.carrier p y M V Q r) Y q t ⊆
      FieldIncidences.candidates F (AuxiliaryActualIncidence.carrier p R M V Q r) Y q t := by
    intro v hv
    obtain ⟨hParent, hSlope⟩ := Finset.mem_filter.mp hv
    obtain ⟨hCarrier, hParent⟩ := Finset.mem_filter.mp hParent
    have hCarrier' : v ∈ AuxiliaryActualIncidence.carrier p R M V Q r :=
      tagged_points_mono (q:=1) (p:=p) (0 : ZMod 1) hy hCarrier
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hCarrier', hParent⟩, hSlope⟩
  cases mode with
  | source p => exact candidate p 1 0
  | internal q s => exact candidate 1 q s.val

/-- If the algebraic prime and the rational linear form meet at the same
point, the prime divides the supplied input. This is the exceptional
internal case when the rational cutoff is allowed to exceed the parent. -/
theorem shared_root_divides_input {n q Q r N : ℕ} [Fact q.Prime]
    (F : FieldIncidences.Form n) (v : ℕ × ℕ)
    (hAnchor : FieldIncidences.evaluation F (r, Q) = (N : ℤ))
    (hQ : Q.Coprime q) (hb : v.2.Coprime q) (hAlg : q ∣ FieldIncidences.norm F v)
    (hCross : (r : ZMod q) * v.2 = (Q : ZMod q) * v.1) : q ∣ N := by
  have qnz : (Q : ZMod q) ≠ 0 := ((ZMod.isUnit_iff_coprime Q q).mpr hQ).ne_zero
  have bnz : (v.2 : ZMod q) ≠ 0 := ((ZMod.isUnit_iff_coprime v.2 q).mpr hb).ne_zero
  have hr : (r : ZMod q) / Q = (v.1 : ZMod q) / v.2 :=
    (div_eq_div_iff qnz bnz).mpr (hCross.trans (mul_comm _ _))
  have hs : FieldIncidences.slope q (r, Q) = FieldIncidences.slope q v := by
    simpa only [FieldIncidences.slope, Prod.fst, Prod.snd, div_eq_mul_inv] using
      congrArg ZMod.val hr
  have root := (FieldIncidences.rootAtSlope F v hb).mp hAlg
  have norm : q ∣ FieldIncidences.norm F (r, Q) :=
    (FieldIncidences.rootAtSlope F (r, Q) hQ).mpr (by rwa [hs])
  simpa only [FieldIncidences.norm, hAnchor, Int.natAbs_natCast] using norm

/-- For an internal hit, coprimality of the rational cofactor with its
parent follows from the shared-root identity if that parent does not
divide the input. This uses no inequality between the cofactor cutoff
and the parent norm. -/
theorem internal_rational_coprime {n q Q r N : ℕ} [Fact q.Prime]
    (F : FieldIncidences.Form n) (v : ℕ × ℕ)
    (hAnchor : FieldIncidences.evaluation F (r, Q) = (N : ℤ))
    (hQ : Q.Coprime q) (hb : v.2.Coprime q) (hAlg : q ∣ FieldIncidences.norm F v)
    (hGeom : Q * v.1 ≤ r * v.2) (hInput : ¬ q ∣ N) :
    (AuxiliaryExecutedArguments.rational 1 Q r v).Coprime q := by
  have qp : q.Prime := Fact.out
  apply Nat.Coprime.symm
  apply qp.coprime_iff_not_dvd.mpr
  intro hDiv
  have hHeight : q ∣ r * v.2 - Q * v.1 := by
    simpa only [AuxiliaryExecutedArguments.rational, AuxiliaryExecutedArguments.height,
      one_dvd, ite_true, Nat.div_one] using hDiv
  have hZero := (ZMod.natCast_eq_zero_iff _ _).mpr hHeight
  rw [Nat.cast_sub hGeom, Nat.cast_mul, Nat.cast_mul] at hZero
  exact hInput (shared_root_divides_input F v hAnchor hQ hb hAlg (sub_eq_zero.mp hZero))

/-- Support of a relaxed internal rational report with the coprimality
fact supplied from the shared-root argument. -/
theorem internal_rational_support_of_coprime {q R M V Q r : ℕ} {v : ℕ × ℕ} {s : ZMod q}
    (hr : 0 < r) (hv : v ∈ FifthChildRationalPopulation.rawBox q M V Q r s)
    (hRaw : FifthPrintedGateWiring.rawChecks v) {f : SmallPart.Factors}
    (hRat : FifthPrintedGateWiring.accepts R (AuxiliaryExecutedArguments.rational 1 Q r v) f)
    (hUnit : (AuxiliaryExecutedArguments.rational 1 Q r v).Coprime q) :
    v ∈ AuxiliaryTaggedPoints.points q 1 R M V Q r s := by
  obtain ⟨hBox, hLt, hLo, hHi, hSlope, hDen⟩ := Finset.mem_filter.mp hv
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hBox
  let k := r * v.2 - Q * v.1
  have hK : AuxiliaryExecutedArguments.rational 1 Q r v = r * v.2 - Q * v.1 := by
    simp [AuxiliaryExecutedArguments.rational, AuxiliaryExecutedArguments.height]
  have hNum : PhysicalRationalHistogram.numerator Q r 1 v ∈
      FifthIncoming.tagNumerators q R M V 1 := by
    change (r * v.2 - Q * v.1) / 1 ∈ _
    rw [Nat.div_one]
    unfold FifthIncoming.tagNumerators SmoothDenominatorMarginal.numerators
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_, hK ▸ hUnit⟩
    · apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      change M * V ≤ 16 * k at hLo
      omega
    · exact (Nat.le_div_iff_mul_le (by decide)).mpr (by
        change 8 * k ≤ M * V at hHi
        simpa [k, mul_comm] using hHi)
    · exact hK ▸ FifthPrintedGateWiring.acceptsSmooth hRat
  have hA : v.1 ∈ Finset.range (r * V + 1) := Finset.mem_range.mpr
    ((Finset.mem_range.mp ha).trans_le ((Nat.le_mul_of_pos_left V hr).trans (Nat.le_succ _)))
  have hB : v.2 ∈ AuxiliaryTaggedPopulation.keptDen V q 1 :=
    Finset.mem_erase.mpr ⟨hRaw.1.ne_one, Finset.mem_erase.mpr
      ⟨fun he => hDen (he ▸ dvd_rfl), Finset.mem_filter.mpr ⟨hb, hRaw.1⟩⟩⟩
  have hEq : Q * v.1 + 1 * PhysicalRationalHistogram.numerator Q r 1 v = r * v.2 := by
    change Q * v.1 + 1 * ((r * v.2 - Q * v.1) / 1) = r * v.2
    rw [Nat.div_one, one_mul, Nat.add_sub_of_le hLt.le]
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, hNum, hEq, hSlope⟩

/-- Joint support for a relaxed internal hit. If the internal prime fails
the shared-root coprimality condition, it already divides the input. -/
theorem relaxed_internal_report_support {n q R Y M V Q r N : ℕ} [Fact q.Prime]
    (F : FieldIncidences.Form n) {v : ℕ × ℕ} {s : ZMod q}
    (hAnchor : FieldIncidences.evaluation F (r, Q) = (N : ℤ))
    (hQ : Q.Coprime q) (hInput : ¬ q ∣ N) (hr : 0 < r)
    (hv : v ∈ FifthChildRationalPopulation.rawBox q M V Q r s)
    (hRaw : FifthPrintedGateWiring.rawChecks v) {f g : SmallPart.Factors}
    (hRat : FifthPrintedGateWiring.accepts R (AuxiliaryExecutedArguments.rational 1 Q r v) f)
    (hAlg : FifthPrintedGateWiring.accepts Y (AuxiliaryExecutedArguments.algebraic q F v) g) :
    v ∈ (AuxiliaryExecutedFrame.Mode.internal q s).ordinarySet F Y R M V Q r := by
  have hAlgDiv := (AuxiliaryExecutedArguments.acceptedAlgebraic hAlg).1
  obtain ⟨_, hGeom, _, _, _, hDen⟩ := Finset.mem_filter.mp hv
  have hB : v.2.Coprime q := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hDen |>.symm
  have hCoprime := internal_rational_coprime F v hAnchor hQ hB hAlgDiv hGeom.le hInput
  have hR := internal_rational_support_of_coprime hr hv hRaw hRat hCoprime
  exact AuxiliaryExecutedArguments.internalAlgebraic hR hAlg

end Stage2RelaxedDescentGlue

#print axioms Stage2RelaxedDescentGlue.optimal_terminal_loss_lt_iff
#print axioms Stage2RelaxedDescentGlue.product_prefix_density
#print axioms Stage2RelaxedDescentGlue.relaxed_report_support
#print axioms Stage2RelaxedDescentGlue.relaxed_candidates_mono
#print axioms Stage2RelaxedDescentGlue.shared_root_divides_input
#print axioms Stage2RelaxedDescentGlue.internal_rational_coprime
#print axioms Stage2RelaxedDescentGlue.internal_rational_support_of_coprime
#print axioms Stage2RelaxedDescentGlue.relaxed_internal_report_support
