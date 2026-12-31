/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedChildLoss

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedMarkRoot

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open Wave3GPrivateTenMainInputs (law degree sigma sigma_pos)
open FiniteExpectation OriginalFiniteCoefficientLaw OriginalFieldLaw OriginalSignedRootTape
open scoped Classical Topology BigOperators


set_option maxHeartbeats 500000
set_option maxRecDepth 16500

private theorem wide {B : ℚ} {N q : ℕ} (large : 2000 ≤ N.size)
    (qp : 0 < q) (qtop : q ≤ 2^topBits N) : (N.size:ℝ) ≤ (sigma N B:ℝ)/q := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr qp)).mpr
  have w := FifthWindowCase.widthMargin (topBits N)
    (Wave3GPrivateTenMainInputs.base N B)
  have cap : topBits N ≤ 2*boxBits (topBits N) (Wave3GPrivateTenMainInputs.base N B) := by omega
  have pow : 2^topBits N ≤ (Wave3GPrivateTenMainInputs.width N B (Wave3GPrivateTenMainInputs.top N))^2 := by
    unfold Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top
    rw [←pow_mul,Nat.mul_comm _ 2]
    exact Nat.pow_le_pow_right (by decide) cap
  have h : N.size*q ≤ sigma N B := by
    unfold sigma
    rw [Nat.mul_comm N.size q]
    have jpos : 0<N.size := (by decide : 0<2000).trans_le large
    have jp : N.size≤N.size^10 := by
      simpa only [pow_one] using Nat.pow_le_pow_right jpos (by decide : 1≤10)
    exact Nat.mul_le_mul (qtop.trans pow) jp
  exact_mod_cast h

theorem per_mark {N n q Q r : ℕ} [Fact q.Prime] {B : ℚ} (large : 2000 ≤ N.size)
    (deg : n+2 ≤ N.size) (qtop : q ≤ 2^topBits N) (q2 : 2 < q)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (adm : admissible q Q r s) :
    (q:ℝ)*finiteMass N.size (sigma N B) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) ≤ 3 := by
  have qp := (Fact.out : q.Prime).pos
  have sw := wide (B:=B) large qp qtop
  have top : topBits N ≤ N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have qj := qtop.trans (Nat.pow_le_pow_right (by decide) top)
  have j : (2000:ℝ) ≤ N.size := by exact_mod_cast large
  have n_le : ((n+2:ℕ):ℝ) ≤ N.size := Nat.cast_le.mpr deg
  have j0 : (0:ℝ) ≤ N.size := Nat.cast_nonneg _
  have v : log (1024*((n+2:ℕ):ℝ)+1024) ≤ Real.pi*((sigma N B:ℝ)/q)^2 := by
    have x := log_le_sub_one_of_pos (by positivity : 0 < (1024:ℝ)*((n+2:ℕ):ℝ)+1024)
    have y := mul_le_mul_of_nonneg_right j j0
    have l : log (1024*((n+2:ℕ):ℝ)+1024) ≤ (N.size:ℝ)^2 := by nlinarith only [x,y,n_le,j]
    exact l.trans ((pow_le_pow_left₀ j0 sw 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))
  exact (affineRoot N.size (sigma N B) ((by decide : 64 ≤ 2000).trans large)
    (sigma_pos B ((by decide : 64 ≤ 2000).trans large)) deg qj q2 f s adm
    ((by linarith only [j] : (2:ℝ) ≤ N.size).trans sw) v (fun _=>0) (by simp)).2.1

end Wave3GMainRetimedMarkRoot

#print axioms Wave3GMainRetimedMarkRoot.per_mark
