/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorCollisions
public import CoppersmithUnaryPeeling

@[expose] public section

namespace Wave3GCollisionBudget

open Finset FieldIncidences Wave3GAncestorCofactor Wave3GAncestorCollisions
open Coppersmith CoppersmithUnaryPeeling

/-- Charge the entire dangerous prime set to integer determinant
classes before the rational smoothness filter. -/
theorem collisionUnion (v : Point) (S : Finset Point) (primes : Finset ℕ) {A B q floor : ℕ}
    (qPos : 0<q) (floorPos : 0<floor) (threshold : ∀p∈primes, floor≤p)
    (bPos : 0<v.2) (prim : v.1.Coprime v.2)
    (vA : v.1≤A ∧ v.2≤A) (width : B≤2*v.2)
    (sites : ∀ w∈S, w.1≤B ∧ w.2≤B)
    (marks : ∀ w∈S, (q:ℤ)∣determinant v w) :
    (S.filter (fun w => ∃ p∈primes, (p:ℤ)∣determinant v w/(q:ℤ))).card ≤
      primes.card*(3*(2*(A*B/(q*floor))+1)) := by
  classical
  let bad (p : ℕ) := S.filter (fun w => (p:ℤ)∣determinant v w/(q:ℤ))
  have eq : S.filter (fun w => ∃p∈primes, (p:ℤ)∣determinant v w/(q:ℤ)) =
      primes.biUnion bad := by
    ext w
    simp only [mem_filter,mem_biUnion,bad]
    constructor
    · rintro ⟨hS,p,hp,hp'⟩
      exact ⟨p,hp,hS,hp'⟩
    · rintro ⟨p,hp,hS,hp'⟩
      exact ⟨hS,p,hp,hp'⟩
  rw [eq]
  apply Finset.card_biUnion_le_card_mul
  intro p hp
  apply (markedCollision v S qPos (floorPos.trans_le (threshold p hp)) bPos prim vA width sites marks).trans
  have numer : A*B/(q*p)≤A*B/(q*floor) := Nat.div_le_div_left (Nat.mul_le_mul_left q (threshold p hp)) (Nat.mul_pos qPos floorPos)
  omega

/-- The collision count's leading exponent fits below the rational
bulk survivor exponent with reserve at least one tenth. This uses the
certified source work cap, so no independent upper bound on pHi is
assumed. -/
theorem collisionRateRoom {B margin : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (m0 : 0 ≤ margin) (incoming : B ≤ s.pLo)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    ((s.pHi+B)/2+B-2*(B-eta_copp))+1/10 ≤
      2*B-s.a1-1/(3*kappa_u*s.pLo) := by
  obtain ⟨p0,pGap,_,low,top,k0,_,work,_,src,_,_⟩ := valid
  let W := (s.pHi+B)/2
  have Wp : 0<W := by
    dsimp only [W]
    linarith only [p0,pGap,close,b_copp_bounds.1]
  have a0 : 0<s.a1 := by linarith only [low,m0,close,a_copp_bounds.1,eta_add_a]
  have acap : s.a1≤24/25 := by linarith only [Bcap,top,m0]
  have b95 : (95:ℝ)/100≤B := by linarith only [close,b_copp_bounds.1]
  have eta : eta_copp≤13/100 := by linarith only [eta_add_a,b_copp_bounds.2,a_copp_bounds.1]
  have kFloor : (7:ℝ)/5≤kappa_u := by linarith only [kappa_u_bounds.1]
  have kInv : (7:ℝ)/10≤1/kappa_u := (le_div_iff₀ k0).mpr (by linarith only [kappa_u_bounds.2])
  have α : (1/kappa_u+kappa_u*W)/(3*s.a1)≤43/50 := by
    have eq : kappa_u*W=kappa_u*(s.pHi+B)/2 := by dsimp only [W]; ring
    rw [eq]
    linarith only [src,work,m0,Bcap]
  have Wcap : W≤127/100 := by
    have fee := (div_le_iff₀ (show 0<3*s.a1 by positivity)).mp α
    have kW := mul_le_mul_of_nonneg_right kFloor Wp.le
    linarith only [fee,acap,kW,kInv]
  have pFloor : (95:ℝ)/100 ≤ s.pLo := b95.trans incoming
  have tCap : 1/(3*kappa_u*s.pLo)≤13/50 := by
    apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) k0) p0)).mpr
    have D := mul_le_mul kFloor pFloor (by norm_num : (0:ℝ)≤95/100) k0.le
    linarith only [D]
  change (W+B-2*(B-eta_copp))+1/10≤_
  linarith only [Wcap,b95,eta,acap,tCap]

end Wave3GCollisionBudget

#print axioms Wave3GCollisionBudget.collisionUnion
#print axioms Wave3GCollisionBudget.collisionRateRoom
