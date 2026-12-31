/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPhysicalSourceObs
public import Wave3GTerminalNorm
import all LateAuxiliaryPoolSupport

@[expose] public section

noncomputable section
namespace Wave3GPhysicalSourceCap

open Filter Real Finset FifthIncoming FifthIncomingPublic AuxiliaryPrintedScales
open ActualFieldDegree
open scoped Topology
open private vectorSupport from LateAuxiliaryPoolSupport

/-- The actual auxiliary source word exposes a signed norm below N³.
The proof uses the completed coefficient law's verified finite support. -/
theorem norm_cap {δ W : ℝ} (dp : 0<δ) (du : δ<2) (wp : 0<W) :
    ∀ᶠ N in atTop, ∀ (n : ℕ),n+2=degree δ N →
    let M := height δ N
    let V := alphabet δ W N
    ∀ {b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
    ∀ Q∈fieldPrimes M, ∀ r∈offsets M, ∀ jp : 0<N.size,
    ∀ xs∈(SharedRootDrawCm.coefficientLaw N n jp).support,
    ∀ (v : ℕ×ℕ) (z : ℤ),v.1≤V → v.2≤V →
    Wave3GPhysicalSourceObs.observe (Q:=Q) (r:=r) (base.form Q r) v xs=some z →
    z.natAbs≤N^3 := by
  filter_upwards [Wave3GTerminalNorm.coefficients dp du,PhysicalAuxiliaryBaseCenter.scales δ dp du,
    AuxiliaryFieldGeometry.alphabetPower δ δ W (1/2) dp dp wp (by norm_num),
    eventually_gt_atTop (0:ℕ)] with N co size power Np
  intro n dn M V b base Q hQ r hr jp xs hx v z av bv hit
  have sp : 0<noise N := Nat.pow_pos (by decide)
  have raw : xs∈(OriginalFiniteCoefficientLaw.vectors (noise N) N.size sp jp (n+2)).support := hx
  have coeff := co dn base Q hQ r hr xs (vectorSupport sp jp (n+2) raw).2
  have VM : V≤M := by
    have vp : 0<V := Nat.pow_pos (by decide)
    rw [←sqrt_eq_rpow] at power
    have v2 : V^2≤M := by exact_mod_cast (le_sqrt (Nat.cast_nonneg V) (Nat.cast_nonneg M)).mp power
    exact (show V≤V^2 by rw [pow_two]; exact Nat.le_mul_of_pos_right V vp).trans v2
  have d : n+2+1≤N := by
    rw [dn]
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n:=degree δ N)).trans_le
      (size.1.trans (Wave3GTerminalNorm.heightLe δ Np)))
  have norm := MainInternalChildLoop.normHeight (sampledForm Q r (base.form Q r) xs) v d
    (by rw [dn]; exact Wave3GTerminalNorm.heightPow δ N) (av.trans VM) (bv.trans VM) coeff
  let c := PhysicalFiniteSampler.decode (n+2) xs
  have complete : xs=VectorCoefficientLaw.listed c := by
    by_contra miss
    have : Wave3GPhysicalSourceObs.observe (Q:=Q) (r:=r) (base.form Q r) v xs=none := by
      unfold Wave3GPhysicalSourceObs.observe
      exact ite_eq_right miss
    rw [this] at hit
    cases hit
  have E : Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) (base.form Q r) v c=z := by
    unfold Wave3GPhysicalSourceObs.observe at hit
    rw [ite_eq_left complete] at hit
    exact Option.some.inj hit
  have physical : FieldIncidences.evaluation (sampledForm Q r (base.form Q r) xs) v=z := by
    rw [complete]
    exact E
  simpa only [FieldIncidences.norm,physical] using norm

end Wave3GPhysicalSourceCap

#print axioms Wave3GPhysicalSourceCap.norm_cap
