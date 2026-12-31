/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryFiniteTransfer
public import AuxiliarySquareExpansion
public import NativeProbeActualMetadata
import all AuxiliaryFiniteTransfer
import all AuxiliarySquareExpansion
import all NativeProbeActualMetadata

@[expose] public section

/-! The original dyadic coefficient experiment has the same root
transfer bounds at every fixed retimed degree and request exponent. -/
noncomputable section
namespace RetimedWideRootTransferCm

open Filter Real IntegerInputScales ActualFieldDegree FifthIncoming
open AuxiliaryPrintedScales (alphabet alphabetScale noise)
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

set_option maxRecDepth 23000
set_option maxHeartbeats 4600000

theorem guards {d K : ℝ} (degreeNonnegative : 0 ≤ d) (capNonnegative : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → log (q:ℝ) ≤ K*H N →
    64 ≤ N.size ∧ degree d N ≤ N.size ∧ q ≤ 2^N.size ∧
      2 ≤ (noise N:ℝ)/(q:ℝ) ∧ log (1024*(degree d N:ℝ)+1024) ≤ Real.pi*((noise N:ℝ)/(q:ℝ))^2 := by
  let E := K+1
  let δ := AuxiliaryPrintedProfile.d
  have Epos : 0 < E := by unfold E; positivity
  have dp : 0 < δ := AuxiliaryPrintedProfile.constants.1
  have strike : K < E := lt_add_one K
  filter_upwards [NativeProbeActualMetadata.degree_half_eventually degreeNonnegative,
    AuxiliaryGaussianTail.room E Epos, (alphabetScale δ E dp Epos).eventually (Ioi_mem_nhds strike),
    timeTop.eventually_gt_atTop 0, InputDegreeScale.sizeTop.eventually_ge_atTop 2048]
    with N half room compare Hpos big
  intro q qp cap
  let V := alphabet δ E N
  let j := (N.size:ℝ)
  let sigma := (noise N:ℝ)
  have j0 : (2048:ℝ) ≤ j := by dsimp only [j]; exact_mod_cast big
  have j1 : 1 ≤ j := by linarith only [j0]
  have jn : 0 ≤ j := by positivity
  have qR : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  have Vp : 0 < V := Nat.pow_pos (by decide)
  have V1 : 1 ≤ (V:ℝ) := Nat.one_le_cast.mpr Vp
  have ratio := (lt_div_iff₀ Hpos).mp compare
  have qV : (q:ℝ) ≤ V := (log_le_log_iff qR (Nat.cast_pos.mpr Vp)).mp (cap.trans ratio.le)
  have sq6 : 1 ≤ sqrt (6:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have square : (q:ℝ) ≤ (V:ℝ)^2 := qV.trans (le_self_pow₀ V1 (by decide))
  have cost : j ≤ sigma/(q:ℝ) := (le_div_iff₀ qR).mpr (calc
    _ ≤ j*(V:ℝ)^2 := mul_le_mul_of_nonneg_left square jn
    _ ≤ j*sqrt 6*(V:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right jn sq6) (sq_nonneg _)
    _ ≤ _ := room)
  have qσ : q ≤ noise N := Nat.cast_le.mp ((one_le_div qR).mp (j1.trans cost))
  have ceil : ⌈sqrt j⌉₊ ≤ N.size := Nat.ceil_le.mpr
    (sqrt_le_iff.mpr ⟨jn,le_self_pow₀ j1 (by decide)⟩)
  have fits : noise N ≤ 2^N.size := Nat.pow_le_pow_right (by decide) ceil
  have degreeFits : degree d N ≤ N.size := by omega
  have logd := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*(degree d N:ℝ)+1024)
  have degreeR : (degree d N:ℝ) ≤ j := Nat.cast_le.mpr degreeFits
  have large := mul_le_mul_of_nonneg_right j0 jn
  have logs : log (1024*(degree d N:ℝ)+1024) ≤ j^2 := by
    nlinarith only [logd,degreeR,large,j0]
  have squared := pow_le_pow_left₀ jn cost 2
  refine ⟨by omega,degreeFits,qσ.trans fits,(by linarith only [j0] : 2≤j).trans cost,?_⟩
  exact (logs.trans squared).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three]))

theorem finite {d K : ℝ} (degreeNonnegative : 0 ≤ d) (capNonnegative : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ n q Q r : ℕ, n+2 = degree d N →
    log (q:ℝ) ≤ K*H N → (q=1 ∨ q.Prime ∧ 2<q) →
    ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q), (q=1 ∨ admissible q Q r s) →
    ∀ F : (Fin (n+2) → ℤ) → ℝ, (∀ x, |F x| ≤ 1) →
    let mass := AuxiliarySquareExpansion.mass (Q:=Q) (r:=r) N f s
    1/(4*(q:ℝ)) ≤ mass ∧ (q:ℝ)*mass ≤ 3 ∧
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s F -
        AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s F| ≤ 16*(q:ℝ)*exp (-(N.size:ℝ)^10) := by
  filter_upwards [guards degreeNonnegative capNonnegative] with N guard
  intro n q Q r deg cap kind f s phase F unit mass
  have qp : 0<q := kind.elim (fun h => h ▸ (by decide)) (fun h => h.1.pos)
  obtain ⟨large, small, fits, flat, wide⟩ := guard q qp cap
  have σ : 0 < noise N := Nat.pow_pos (by decide)
  rcases kind with eq | ⟨prime, odd⟩
  · subst q
    simp only [mass, AuxiliarySquareExpansion.mass, AuxiliaryFiniteTransfer.finite, AuxiliaryFiniteTransfer.ideal,
      Nat.cast_one, one_mul, mul_one]
    refine ⟨by norm_num, by norm_num, ?_⟩
    exact (DyadicSearchLaw.originalSigned N.size (noise N) (n+2) large σ (deg ▸ small) F unit).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤16) (exp_pos _).le)
  · let : Fact q.Prime := ⟨prime⟩
    simp only [mass, AuxiliarySquareExpansion.mass, AuxiliaryFiniteTransfer.finite, AuxiliaryFiniteTransfer.ideal,
      ite_eq_right prime.ne_one]
    exact OriginalSignedRootTape.affineRoot N.size (noise N) large σ (deg ▸ small)
      fits odd f s (phase.resolve_left prime.ne_one) flat (deg ▸ wide) F unit

end RetimedWideRootTransferCm

#print axioms RetimedWideRootTransferCm.finite
