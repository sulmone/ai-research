/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedExactReaderIterationCm
public import Wave3GMainRetimedSmoothTail
public import MainMarkedOctaveSummationCm

@[expose] public section

/-! Charge an entire literal Main source band using its original owned
points and the actual marked-reader erase mask on the same word. -/
noncomputable section
namespace MainTenSourceErasureCm

open Filter Finset Real IntegerInputScales FiniteExpectation
open FifthIncoming FifthIncomingPublic
open Wave3GPrivateTenMainInputs (law fieldHeight degree)
open Wave3GMainRetimedIncidence (load rawLoss ordinaryPoints)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 7900000

theorem flagged {Ω S : Type} [Fintype S] (P : Law Ω) (mark : Ω → S → Prop)
    (I : Ω×S → ℝ) (bad : Ω×S → Prop) :
    PhysicalRootedLaw.count P mark (fun z => if bad z then I z else 0) ≤
      sqrt (PhysicalRootedLaw.count P mark (fun z => (I z)^2)) *
      sqrt (PhysicalRootedLaw.count P mark (fun z => if bad z then 1 else 0)) := by
  let F := P.support ×ˢ (univ : Finset S)
  let w := PhysicalRootedLaw.weight P mark
  let u := fun z => sqrt (w z)*I z
  let v := fun z => sqrt (w z)*(if bad z then (1:ℝ) else 0)
  have nonneg (z : Ω×S) (hz : z∈F) : 0 ≤ w z := by
    unfold w PhysicalRootedLaw.weight
    split
    · exact P.positive z.1 (mem_product.mp hz).1
    · exact le_rfl
  have product : ∑z∈F,u z*v z =
      ∑z∈F,w z*(if bad z then I z else 0) := by
    apply sum_congr rfl
    intro z hz
    dsimp only [u,v]
    by_cases fails : bad z
    · rw [ite_eq_left fails,ite_eq_left fails,mul_one,
        show sqrt (w z)*I z*sqrt (w z) = (sqrt (w z))^2*I z by ring,
        sq_sqrt (nonneg z hz)]
    · simp only [ite_eq_right fails,mul_zero]
  have first : ∑z∈F,(u z)^2 = ∑z∈F,w z*(I z)^2 := by
    exact sum_congr rfl (fun z hz => by dsimp only [u]; rw [mul_pow,sq_sqrt (nonneg z hz)])
  have second : ∑z∈F,(v z)^2 = ∑z∈F,w z*(if bad z then 1 else 0) := by
    apply sum_congr rfl
    intro z hz
    dsimp only [v]
    rw [mul_pow,sq_sqrt (nonneg z hz)]
    by_cases fails : bad z <;> simp only [fails,ite_true,ite_false,one_pow,zero_pow (by decide : 2 ≠ 0)]
  have bound := Real.sum_mul_le_sqrt_mul_sqrt F u v
  rw [product,first,second] at bound
  rw [PhysicalRootedLaw.sum P mark _,PhysicalRootedLaw.sum P mark _,PhysicalRootedLaw.sum P mark _] at bound
  exact bound

theorem lossBudget {ι : Type} [Fintype ι] (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    {N n y b V P : ℕ} {B : ℚ} (τ : ℕ→ℝ)
    (large : 64 ≤ N.size) (env : 0 < envSize (fieldHeight N)) (deg : degree N=n+2)
    (yp : y≤P) (qQ : ∀ Q∈fieldPrimes (fieldHeight N),∀ i,q i<Q)
    (qV : ∀ i,q i≤V/2) (qN : ∀ i,¬q i∣N) (τ0 : ∀ p∈sourcePrimes P,0≤τ p)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (anchor : ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),
      FieldIncidences.evaluation (f Q r) (r,Q) = (N:ℤ))
    (K : ℝ) (K0 : 0≤K) :
    let L := law N B large env
    let I := fun (i : ι) (z : PhysicalRootedLaw.Tape × ZMod (q i)) =>
      load y b (fieldHeight N) V P τ f z.1.1.1 z.1.1.2 z.2 z.1.2
    let m := fun i => PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
      (fun z => if bad i z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)
    (∀ i,PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f) (fun z => (I i z)^2) ≤ (K/q i)^2) →
    L.mean (fun z => rawLoss q bad n y b (fieldHeight N) V P z.1.1 z.1.2 τ (f z.1.1 z.1.2) z.2) ≤
      K*sqrt (∑i,1/(q i:ℝ))*sqrt (∑i,m i/q i) := by
  intro L I m energy
  have step := Wave3GMainRetimedChildLoss.marked_loss q bad τ (b:=b) (B:=B) large env deg yp qQ qV qN τ0 f anchor
  let a := fun i => (1:ℝ)/q i
  let c := fun i => m i/q i
  have a0 i : 0 ≤ a i := one_div_nonneg.mpr (Nat.cast_nonneg _)
  have m0 i : 0 ≤ m i := by
    unfold m PhysicalRootedLaw.count
    apply L.mean_nonneg
    intro z _
    apply sum_nonneg
    intro s _
    split
    · dsimp only; split
      · exact zero_le_one
      · exact le_rfl
    · exact le_rfl
  have c0 i : 0 ≤ c i := div_nonneg (m0 i) (Nat.cast_nonneg _)
  have each (i : ι) :
      PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
        (fun z => if bad i z.1.1.1 z.1.1.2 z.2 z.1.2 then I i z else 0) ≤
        K*(sqrt (a i)*sqrt (c i)) := by
    have h := flagged L (PhysicalRootedLaw.mark f) (I i)
      (fun z=>bad i z.1.1.1 z.1.1.2 z.2 z.1.2)
    change _ ≤ _*sqrt (m i) at h
    have bound := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (energy i)) (sqrt_nonneg (m i))
    have q0 : 0 < (q i:ℝ) := Nat.cast_pos.mpr (Fact.out : (q i).Prime).pos
    have roots : sqrt (a i)*sqrt (c i)=sqrt (m i)/q i := by
      rw [←sqrt_mul (a0 i)]
      have eq : a i*c i=m i/(q i:ℝ)^2 := by dsimp only [a,c]; field_simp [q0.ne']
      rw [eq,sqrt_div (m0 i),sqrt_sq q0.le]
    exact h.trans (bound.trans_eq (by rw [sqrt_sq (div_nonneg K0 q0.le),roots]; ring))
  apply step.trans
  calc
    _ ≤ ∑i,K*(sqrt (a i)*sqrt (c i)) := sum_le_sum (fun i _=>each i)
    _ = K*(∑i,sqrt (a i)*sqrt (c i)) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ K0
      have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i=>sqrt (a i)) (fun i=>sqrt (c i))
      simpa only [sq_sqrt (a0 _),sq_sqrt (c0 _)] using cs

end MainTenSourceErasureCm

#print axioms MainTenSourceErasureCm.flagged
#print axioms MainTenSourceErasureCm.lossBudget
