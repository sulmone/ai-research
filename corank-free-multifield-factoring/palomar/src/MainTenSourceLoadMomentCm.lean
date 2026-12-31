/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedLoadDebit
public import MainTenSourceErasureCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The source load square is measured under the same retimed marked
law consumed by the erasure charge. The rational square, gated
pair bound and reciprocal source weights use the same pooled strip. -/
noncomputable section
namespace MainTenSourceLoadMomentCm

open Finset Real FifthIncoming FifthIncomingPublic
open Wave3GPrivateTenMainInputs (law fieldHeight degree)
open Wave3GMainRetimedIncidence (load)
open Wave3GMainRetimedLoadDebit (sampler)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6700000

theorem reached {N n q y z V P : ℕ} [Fact q.Prime] {B : ℚ}
    (large : 64≤N.size) (env : 0<envSize (fieldHeight N)) (deg : degree N=n+2)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (τ : ℕ→ℝ)
    (a c m K L : ℝ) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (mp : 0 < m) (K0 : 0 ≤ K)
    (norm : a*(m*c)≤L/q) (diagonal : (q:ℝ) ≤ m*c^2)
    (rationalSquare : sourceSquareMean q y (fieldHeight N) V P≤52*m^2)
    (cap : ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),∀ s : ZMod q,
      ∀ v∈sourcePoints q y (fieldHeight N) V P Q r s,∀ xs,
        let W := sourceWeight q y (fieldHeight N) V P Q r τ (fun _ _ _=>True)
        0≤W v xs ∧ W v xs≤a)
    (pair : ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),∀ s : ZMod q,
      admissible q Q r s →
      ∀ v∈sourcePoints q y (fieldHeight N) V P Q r s,
      ∀ w∈sourcePoints q y (fieldHeight N) V P Q r s,v≠w →
      DyadicCoefficientDraw.tape (Wave3GPrivateTenMainInputs.sigma N B) N.size (n+2)
        (fun xs=>sourcePointTest q z Q r (f Q r) s v xs*sourcePointTest q z Q r (f Q r) s w xs)≤K*c^2/q) :
    PhysicalRootedLaw.count (law N B large env) (PhysicalRootedLaw.mark (q:=q) f)
      (fun u=>(load y z (fieldHeight N) V P τ f u.1.1.1 u.1.1.2 u.2 u.1.2)^2) ≤
      (14+52*K)*(L/q)^2 := by
  let M := fieldHeight N
  let u := sampler N B large
  let W := fun Q r (_ : ZMod q)=>sourceWeight q y M V P Q r τ (fun _ _ _=>True)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have β0 : 0≤K*c^2 := mul_nonneg K0 (sq_nonneg _)
  have off (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (s : ZMod q)
      (admissibleRoot : admissible q Q r s) (v : ℕ×ℕ) (hv : v∈sourcePoints q y M V P Q r s)
      (w : ℕ×ℕ) (hw : w∈sourcePoints q y M V P Q r s) (distinct : v≠w) :
      SamplerTransfer.vector u.mean (n+2)
        (fun xs=>sourcePointTest q z Q r (f Q r) s v xs*sourcePointTest q z Q r (f Q r) s w xs)≤K*c^2/q := by
    change DyadicCoefficientDraw.tape (Wave3GPrivateTenMainInputs.sigma N B) N.size (n+2) _ ≤ _
    exact pair Q hQ r hr s admissibleRoot v hv w hw distinct
  have energy := finiteWeightedEnvironment u (n+2) q y z M V P env f β0 mp W cap off
  have square : (q:ℝ)*m+((q:ℝ)/(4*m)+K*c^2)*sourceSquareMean q y M V P≤
      (14+52*K)*(m*c)^2 := by
    have bound := mul_le_mul_of_nonneg_left rationalSquare
      (add_nonneg (div_nonneg qp.le (by positivity : 0≤4*m)) β0)
    have e : ((q:ℝ)/(4*m)+K*c^2)*(52*m^2)=13*q*m+52*K*(m*c)^2 := by field_simp [mp.ne'] <;> ring
    rw [e] at bound
    have diag := mul_le_mul_of_nonneg_right diagonal mp.le
    nlinarith only [bound,diag]
  have join := energy.trans (mul_le_mul_of_nonneg_left square (sq_nonneg a))
  have paid := pow_le_pow_left₀ (mul_nonneg a0 (mul_nonneg mp.le c0)) norm 2
  rw [show a^2*((14+52*K)*(m*c)^2)=(14+52*K)*(a*(m*c))^2 by ring] at join
  have exactCount := Wave3GMainRetimedLoadDebit.mark_eq (q:=q) (B:=B) large env deg f
    (fun Q r s xs=>(load y z M V P τ f Q r s xs)^2)
  rw [exactCount]
  change markedMean u M f (fun Q r s xs=>(sourceLoad y z M V P f W Q r s xs)^2)≤_
  rw [sourceLoadOnMark]
  exact join.trans (mul_le_mul_of_nonneg_left paid (by positivity))

end MainTenSourceLoadMomentCm

#print axioms MainTenSourceLoadMomentCm.reached
