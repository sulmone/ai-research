/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceGuardPrice

@[expose] public section

noncomputable section
namespace Wave3GRationalGuardRate

open Real Filter Finset IntegerInputScales AuxiliaryPrintedScales FifthIncoming FifthChildRationalGrid
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

/-- The actual rational deficiency and both grid failures cost only a
fixed subexponential prefactor divided by the rational reference. -/
theorem actual_full (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {κ W a qLo qHi ε : ℝ}
    (κp : 0<κ) (Wp : 0<W) (W1 : W<1) (ap : 0<a) (qlp : 0<qLo) (qhp : 0<qHi)
    (ep : 0<ε) (room : 1/κ/(3*a)<qLo) (uLo : a/4096<1/κ) (uHi : 1/κ<a)
    (massRoom : 0<2*W-qHi-1/κ/(3*a)-ε) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (q : ℕ) [Fact q.Prime],
      alphabet κ qLo N≤q → q≤alphabet κ qHi N → q≤alphabet κ W N →
      let M := height κ N
      let V := alphabet κ W N
      let y := alphabet κ a N
      let m := childReference q y M V
      let j := ShortDescent.angleBins N
      let j' := N.size^3
      exp ((2*W-qHi-1/κ/(3*a)-ε)*H N)≤ m ∧
      (∀k : ℕ,k=j ∨ k=j' → ∀Q∈fieldPrimes M,∀i l,
        cellReference q y k M V Q i l+cellAllowance C q k M V Q i
          (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey k V) l)≤2097153*m/(k:ℝ)^2) ∧
      markedMean q M (fun Q r s =>
        if deficient q y M V Q r s ∨ m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s ∨
          m^2/(j':ℝ)^4<sumErrors C q y j' M V Q r s then 1 else 0)≤
        exp (-((2*W-qHi-1/κ/(3*a)-2*ε)*H N)) := by
  obtain ⟨C,C0,grid⟩ := Wave3GRationalBulkGrid.actual rh grh κp Wp W1 ap qlp qhp ep room uLo uHi massRoom
  refine ⟨C,C0,?_⟩
  filter_upwards [grid,Wave3GSourceGuardPrice.grid_prefactor 202752 ε ep,
    AuxiliaryFieldGeometry.alphabetPower κ κ W (1/2) κp κp Wp (by norm_num),
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_ge_atTop 32,
    IntegerInputScales.geometry,timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    OriginalWeightedExcess.meshPrices 0 0 1 le_rfl le_rfl zero_lt_one] with
    N cells pref Vcap M32 geom Hp Np angles
  intro q prime ql qh qV M V y m j j'
  obtain ⟨mLower,d,grid⟩ := cells q ql qh qV
  refine ⟨mLower,fun k hk => (grid k hk).2,?_⟩
  have mP : 0 < m := (exp_pos _).trans_le mLower
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have M2 : M^2≤N := by
    let d := ActualFieldDegree.degree κ N
    have d2 : (2:ℝ)≤d := Nat.cast_le.mpr ((by decide : 2≤3).trans (ActualFieldDegree.rounding _).2.1)
    have pos : 0<(N:ℝ) := Nat.cast_pos.mpr Np
    have h : (M:ℝ)≤(N:ℝ)^(1/(d:ℝ)) := Nat.floor_le (rpow_nonneg pos.le _)
    have l := pow_le_pow_left₀ (Nat.cast_nonneg M) h 2
    have t : ((N:ℝ)^(1/(d:ℝ)))^2≤N := by
      rw [←rpow_natCast,←rpow_mul pos.le]
      have q : (1/(d:ℝ))*(2:ℕ)≤1 := by
        rw [div_mul_eq_mul_div,one_mul,Nat.cast_ofNat]
        exact (div_le_one (by linarith only [d2])).mpr d2
      exact (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr Np) q).trans_eq (rpow_one _)
    exact_mod_cast l.trans t
  have MN : M≤N :=
    (Nat.le_mul_of_pos_right M (show 0<M from (by decide : 0<32).trans_le M32)).trans
      (by simpa only [pow_two] using M2)
  have V2 : V^2≤M := by
    have h : ((M:ℝ)^(1/2:ℝ))^2=M := by
      rw [←rpow_natCast,←rpow_mul Mp.le,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,rpow_one]
    have b := (pow_le_pow_left₀ (Nat.cast_nonneg V) Vcap 2).trans_eq h
    exact_mod_cast b
  have endN : productEnd M V≤N := by
    unfold productEnd numeratorEnd
    calc
      _ ≤ (M*V)*V := Nat.mul_le_mul_right V (Nat.div_le_self _ _)
      _ = M*V^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_left M V2).trans (by simpa only [pow_two] using M2)
  have L0 : 0≤log (M:ℝ) := log_nonneg (Nat.one_le_cast.mpr (by omega))
  have Lsize : log (M:ℝ)≤(N.size:ℝ) := by
    have a := log_le_log Mp (Nat.cast_le.mpr (MN.trans (Nat.lt_size_self N).le))
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at a
    have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)
    linarith only [a,b]
  have sizeEnd : ((productEnd M V).size:ℝ)≤(N.size:ℝ) := Nat.cast_le.mpr (Nat.size_le_size endN)
  let e := exp (ε*H N)/3/m
  have num (k : ℕ) (hk : k=j ∨ k=j') :
      67584*log (M:ℝ)*((productEnd M V).size:ℝ)*(k:ℝ)^4/m≤e := by
    have b := mul_le_mul Lsize sizeEnd (Nat.cast_nonneg _) (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤67584)) (show 0≤(k:ℝ)^4 by positivity)
    have t := pref k hk
    have u : 67584*log (M:ℝ)*((productEnd M V).size:ℝ)*(k:ℝ)^4≤exp (ε*H N)/3 := by
      nlinarith only [h,t,show (202752:ℝ)=3*67584 by norm_num]
    exact div_le_div_of_nonneg_right u mP.le
  have j1 : (1:ℝ)≤j := Nat.one_le_cast.mpr angles.1
  have base : 67584*log (M:ℝ)*((productEnd M V).size:ℝ)/m≤e := by
    apply le_trans _ (num j (Or.inl rfl))
    apply div_le_div_of_nonneg_right _ mP.le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ j1)
  have fine (k : ℕ) (hk : k=j ∨ k=j') :
      markedMean q M (fun Q r s => if m^2/(k:ℝ)^4<sumErrors C q y k M V Q r s then 1 else 0)≤e := by
    calc
      _ ≤ 4224*log (M:ℝ)*((productEnd M V).size:ℝ)*(k:ℝ)^4/m := (grid k hk).1
      _ ≤ 67584*log (M:ℝ)*((productEnd M V).size:ℝ)*(k:ℝ)^4/m := by
        apply div_le_div_of_nonneg_right _ mP.le
        have b := mul_le_mul_of_nonneg_right (by norm_num : (4224:ℝ)≤67584)
          (show 0≤log (M:ℝ)*((productEnd M V).size:ℝ)*(k:ℝ)^4 by positivity)
        simpa only [mul_assoc] using b
      _ ≤ _ := num k hk
  let g (Q r : ℕ) (s : ZMod q) : ℝ := if deficient q y M V Q r s then 1 else 0
  let h (k Q r : ℕ) (s : ZMod q) : ℝ := if m^2/(k:ℝ)^4<sumErrors C q y k M V Q r s then 1 else 0
  have gEq : markedMean q M g=badProbability q y M V := by
    unfold markedMean badProbability
    congr 1
    unfold originalMean
    congr 1
    apply sum_congr rfl
    intro Q _
    apply sum_congr rfl
    intro r _
    unfold badCount
    rw [show (((univ : Finset (ZMod q)).filter (deficient q y M V Q r)).card:ℝ)=
        ∑s∈(univ : Finset (ZMod q)).filter (deficient q y M V Q r),(1:ℝ) by simp,sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases yes : deficient q y M V Q r s
    · simp [g,yes,yes.1]
    · by_cases ad : admissible q Q r s <;> simp [g,yes,ad]
  have upper := markedMono q M
    (fun Q r s => if deficient q y M V Q r s ∨ m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s ∨
      m^2/(j':ℝ)^4<sumErrors C q y j' M V Q r s then 1 else 0)
    (fun Q r s => g Q r s+h j Q r s+h j' Q r s) (by
      intro Q _ r _ s _
      unfold g h
      by_cases a : deficient q y M V Q r s <;>
        by_cases b : m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s <;>
          by_cases c : m^2/(j':ℝ)^4<sumErrors C q y j' M V Q r s <;> simp [a,b,c])
  rw [markedAdd,markedAdd,gEq] at upper
  have defLost := d.trans base
  have u := fine j (Or.inl rfl)
  have v := fine j' (Or.inr rfl)
  apply upper.trans
  have sum : badProbability q y M V + markedMean q M (h j) +markedMean q M (h j') ≤ exp (ε*H N)/m := by
    change markedMean q M (h j)≤e at u
    change markedMean q M (h j')≤e at v
    dsimp only [e] at defLost u v
    linarith only [defLost,u,v,show exp (ε*H N)/3/m*3=exp (ε*H N)/m by ring]
  refine sum.trans ?_
  apply (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) mLower).trans_eq
  rw [div_eq_mul_inv,←exp_neg,←exp_add]
  congr 1
  ring

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {κ W a qLo qHi ε : ℝ}
    (κp : 0<κ) (Wp : 0<W) (W1 : W<1) (ap : 0<a) (qlp : 0<qLo) (qhp : 0<qHi)
    (ep : 0<ε) (room : 1/κ/(3*a)<qLo) (uLo : a/4096<1/κ) (uHi : 1/κ<a)
    (massRoom : 0<2*W-qHi-1/κ/(3*a)-ε) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (q : ℕ) [Fact q.Prime],
      alphabet κ qLo N≤q → q≤alphabet κ qHi N → q≤alphabet κ W N →
      let M := height κ N
      let V := alphabet κ W N
      let y := alphabet κ a N
      let m := childReference q y M V
      let j := ShortDescent.angleBins N
      let j' := N.size^3
      markedMean q M (fun Q r s =>
        if deficient q y M V Q r s ∨ m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s ∨
          m^2/(j':ℝ)^4<sumErrors C q y j' M V Q r s then 1 else 0)≤
        exp (-((2*W-qHi-1/κ/(3*a)-2*ε)*H N)) := by
  obtain ⟨C,C0,full⟩ := actual_full rh grh κp Wp W1 ap qlp qhp ep room uLo uHi massRoom
  refine ⟨C,C0,?_⟩
  filter_upwards [full] with N full
  intro q prime low high range
  exact (full q low high range).2.2

end Wave3GRationalGuardRate

#print axioms Wave3GRationalGuardRate.actual
#print axioms Wave3GRationalGuardRate.actual_full
