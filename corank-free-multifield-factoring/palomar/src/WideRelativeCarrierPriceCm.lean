module

public import Stage2RelaxedCarrier

@[expose] public section

/-! Keep the attained parent and tag in the wide carrier reference.
This retains the exact V²/(pq) factor used by Brown's padded rank. -/
noncomputable section
namespace WideRelativeCarrierPriceCm

open Filter Real IntegerInputScales AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open AuxiliaryTaggedPopulation (reference den)
open AuxiliaryRationalReference (finiteVolume logDenCost alphTop)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3400000

theorem reference_price (rh : RiemannHypothesis) {d W dA A dP P dQ Q ε : ℝ}
    (hd : 0 < d) (hW : 0 < W) (hdA : 0 < dA) (hA : 0 < A)
    (hdP : 0 < dP) (hP : 0 < P) (hdQ : 0 < dQ) (hQ : 0 < Q) (hε : 0 < ε)
    (room : 1 / d / (3 * A) + ε/2 < Q) :
    ∀ᶠ N : ℕ in atTop, ∀ q p : ℕ, 0<p → p≤alphabet dP P N →
      (q=1 ∨ q.Prime ∧ alphabet dQ Q N≤q) →
      let M := height d N
      let V := alphabet d W N
      let y := alphabet dA A N
      (V : ℝ)^2/((p : ℝ)*q) * exp (-((1/d/(3*A)+ε)*H N)) ≤ reference q p y M V := by
  let widths := alphabet d W
  have half := half_pos hε
  filter_upwards [Stage2RelaxedCarrier.tagged_numerator_floor rh hd hW hdA hA hdP hP hdQ hQ half room,
    (alphTop d W hd hW).eventually (den rh),(alphTop d W hd hW).eventually_gt_atTop 1,
    logDenCost d W (ε/2) hd hW half,(AuxiliaryFieldGeometry.heightTop d hd).eventually_gt_atTop 0]
      with N counted dens wide denom high
  intro q p pPos pCap mode M V y
  have qPos : 0<q := mode.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h.1.pos)
  obtain ⟨numPos,num⟩ := counted q p pPos pCap mode
  have finite := finiteVolume qPos pPos high wide (exp_pos _).le numPos num (dens q p)
  have vp : 0 < (V : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans wide)
  have vl : 0 < log (V : ℝ) := log_pos (Nat.one_lt_cast.mpr wide)
  have pp : 0 < (p : ℝ) := Nat.cast_pos.mpr pPos
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr qPos
  have paid : (8192 : ℝ) * log (V : ℝ) ≤ exp (ε/2*H N) :=
    (log_le_iff_le_exp (by positivity)).mp denom
  have exact : (V : ℝ)^2/((p:ℝ)*q)*exp (-((1/d/(3*A)+ε)*H N)) =
      (V : ℝ)^2*exp (-((1/d/(3*A)+ε/2)*H N))/(8192*p*q*log (V : ℝ)) *
        ((8192 : ℝ)*log (V : ℝ)/exp (ε/2*H N)) := by
    rw [show -((1/d/(3*A)+ε)*H N) = -((1/d/(3*A)+ε/2)*H N)-(ε/2*H N) by ring,exp_sub]
    field_simp [vp.ne',vl.ne',pp.ne',qp.ne']
  rw [exact]
  exact (mul_le_of_le_one_right (by positivity) ((div_le_one (exp_pos _)).mpr paid)).trans finite

end WideRelativeCarrierPriceCm

#print axioms WideRelativeCarrierPriceCm.reference_price
