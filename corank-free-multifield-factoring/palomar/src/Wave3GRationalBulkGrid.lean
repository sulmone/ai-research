/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkRationalReference
public import Wave3GRationalNearIndex
public import Wave3GRationalGridPrice

@[expose] public section

noncomputable section
namespace Wave3GRationalBulkGrid

open Real Filter Finset IntegerInputScales AuxiliaryPrintedScales FifthIncoming
open FifthChildRationalGrid
open scoped Classical Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

/-- Both rational guards are proved on the actual rounded bulk box.
The printed mesh pays close coefficient pairs and the coarse mesh
pays deletion of the ancestor-centered slope corridor. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {κ W a qLo qHi ε : ℝ}
    (κp : 0<κ) (Wp : 0<W) (W1 : W<1) (ap : 0<a) (qlp : 0<qLo) (qhp : 0<qHi)
    (ep : 0<ε) (room : 1/κ/(3*a)<qLo) (uLo : a/4096<1/κ) (uHi : 1/κ<a)
    (massRoom : 0<2*W-qHi-1/κ/(3*a)-ε) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀(q : ℕ) [Fact q.Prime],
      alphabet κ qLo N≤q → q≤alphabet κ qHi N → q≤alphabet κ W N →
      let M := height κ N
      let V := alphabet κ W N
      let y := alphabet κ a N
      let m := childReference q y M V
      exp ((2*W-qHi-1/κ/(3*a)-ε)*H N)≤ m ∧
      badProbability q y M V≤67584*log (M:ℝ)*((productEnd M V).size:ℝ)/m ∧
      ∀j : ℕ,j=ShortDescent.angleBins N ∨ j=N.size^3 →
        markedMean q M (fun Q r s =>
          if m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s then 1 else 0)≤
            4224*log (M:ℝ)*((productEnd M V).size:ℝ)*(j:ℝ)^4/m ∧
        ∀Q∈fieldPrimes M,∀i k,
          cellReference q y j M V Q i k+cellAllowance C q j M V Q i
            (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤2097153*m/(j:ℝ)^2 := by
  obtain ⟨C,C0,grid⟩ := Wave3GRationalGridPrice.bad_mass rh grh
  obtain ⟨C',C'0,deficiency⟩ := deficientProbability grh
  refine ⟨C,C0,?_⟩
  filter_upwards [Wave3GBulkRationalReference.actual rh κp Wp ap qlp qhp ep room,
    Wave3GRationalNearCells.cells_at rh κp Wp,Wave3GRationalNearCells.meshes_at_input Wp,
    Wave3GRationalNearIndex.actual κp Wp ap uLo uHi,
    Wave3GRationalGridPrice.allowance_mesh κp Wp W1 C0,
    Wave3GRationalGridPrice.whole_allowance_mesh κp Wp W1 C'0,
    AuxiliaryFieldGeometry.alphabetPower κ κ W (1/2) κp κp Wp (by norm_num),
    AuxiliaryFieldGeometry.alphabetPower κ κ a (1/2) κp κp ap (by norm_num),
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually AuxiliaryFieldGeometry.priceSmall,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1] with
      N references cells meshes idx allowance whole Vs ys M32 costs H1
  intro q prime ql qh qV M V y m
  have Hp := zero_lt_one.trans_le H1
  have qp := prime.out.pos
  have Mp : 0<M := (by decide : 0<32).trans_le M32
  have Vp : 0<V := Nat.pow_pos (by decide)
  obtain ⟨ref,refCap⟩ := references q prime.out ql qh
  have m1 : 1≤m := (one_le_exp (mul_nonneg massRoom.le Hp.le)).trans ref
  have mp := zero_lt_one.trans_le m1
  have M4 : 4≤M := (by decide : 4≤32).trans M32
  have Mc : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have M4r : 4≤(M:ℝ) := Nat.cast_le.mpr M4
  have Vsq : (V:ℝ)^2≤M := by
    have z := pow_le_pow_left₀ (Nat.cast_nonneg V) Vs 2
    have h : ((M:ℝ)^(1/2:ℝ))^2=M := by
      rw [←rpow_natCast,←rpow_mul Mc.le,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,rpow_one]
    exact z.trans_eq h
  have cap : (M:ℝ)^(1/2:ℝ)≤(M:ℝ)/2 := by
    rw [←sqrt_eq_rpow]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right M4r Mc.le]
  have VM : V≤3*M/4 := by
    have v : 2*(V:ℝ)≤M := by linarith only [Vs.trans cap]
    have u : 2*V≤M := by exact_mod_cast v
    omega
  have yM : y≤3*M/4 := by
    have v : 2*(y:ℝ)≤M := by linarith only [ys.trans cap]
    have u : 2*y≤M := by exact_mod_cast v
    omega
  have room : productEnd M V≤M^2 := by
    unfold productEnd numeratorEnd
    have v : V^2≤M := by exact_mod_cast Vsq
    calc
      _ ≤ (M*V)*V := Nat.mul_le_mul_right V (Nat.div_le_self _ _)
      _ = M*V^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_left M v).trans_eq (by ring)
  have env : 0<envSize M :=
    (div_pos (sq_pos_of_pos Mc) (mul_pos (by norm_num)
      (log_pos (Nat.one_lt_cast.mpr (by omega : 1<M))))).trans_le (FifthOwnRationalPopulation.envLower rh M32 costs)
  have deficient := deficiency q y M V Mp yM VM (qV.trans VM) env mp
    (fun Q hQ => by
      have t := whole q y 2 qp (by decide)
        (by norm_num only [Nat.cast_ofNat];linarith only [H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) qV m1 Q hQ
      simpa only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num] using t)
  refine ⟨ref,deficient.trans (FifthChildRationalPopulation.finiteFailureBound rh M32 qp mp costs room),?_⟩
  obtain ⟨wide,X1,uL,uU,Ylo,Yhi⟩ := idx
  intro j js
  obtain ⟨j2,jlog,rlo,rhi⟩ := meshes _ uL uU j js
  have jp : 0<j := (by decide : 0<2).trans_le j2
  have jp' : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  obtain ⟨capA,capB⟩ := cells (bits κ a N) j wide X1 uL uU Ylo Yhi j2 jlog rlo rhi
  refine ⟨grid q y j M V jp M32 Vp yM VM (qV.trans VM) room costs mp,?_⟩
  intro Q hQ i k
  have a := Wave3GRationalNearCells.cap_cell M4 prime.out jp hQ (capA i) (capB k)
  have b := allowance q y j qp jp (jlog.trans (by nlinarith only [Hp.le,W1])) qV m1 Q hQ i k
  have t : 524288*Wave3GRationalNearCells.reference q y M V/(j:ℝ)^2≤524288*(4*m)/(j:ℝ)^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left refCap (by norm_num : (0:ℝ)≤524288)) (sq_nonneg (j:ℝ))
  exact (add_le_add (a.trans t) b).trans_eq (by ring)

end Wave3GRationalBulkGrid

#print axioms Wave3GRationalBulkGrid.actual
