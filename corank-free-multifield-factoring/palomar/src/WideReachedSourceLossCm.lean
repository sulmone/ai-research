/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedSuffixDebitCm
public import RetimedWideChildExchangeCm
public import RetimedWideMarkedChildMassCm

@[expose] public section

/-! The accepted source row charges bad children on its own reached
field, then uses the already accumulated physical suffix mass. -/
noncomputable section
namespace WideReachedSourceLossCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryChildDebit (childMass)
open AuxiliaryCleanTape (tapeMean rangeSum)
open BitAuxiliaryNumberSchedule (Frame)
open WideReachedSuffixDebitCm (Resident status)
open WideReachedTreeDebitCm (Good)
open LateAuxiliaryRowDebit (factor seed)
open FieldIncidences (Point)
open scoped Classical BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7600000

abbrev Child (C : Finset ℕ) := (C : Type)

theorem source {N n M p : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (resident : Resident N) (R : Frame) (rows : List Frame) (C : Finset ℕ)
    [∀ q : Child C, Fact q.val.Prime]
    (sourceSet : ℕ→ℕ→Finset Point) (w : ℝ) (w0 : 0≤w)
    (keep direct : ℕ→ℕ→List (Option ℤ)→Prop) (prices : ℕ→ℝ)
    (anchor : ∀Q∈fieldPrimes M,∀r∈offsets M,FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ))
    (qcop : ∀Q∈fieldPrimes M,∀q∈C,Q.Coprime q) (qrough : ∀q∈C,¬q∣N)
    (complete : ∀Q r xs,xs.length=n+2 → keep Q r xs →
      xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (pointwise : ∀Q∈fieldPrimes M,∀ r∈offsets M,∀xs : List (Option ℤ),xs.length=n+2 → keep Q r xs →
      (if ¬Good (resident Q r xs) (.source p) (R::rows) then 1 else 0:ℝ)≤
        (if direct Q r xs then 1 else 0)+w*RetimedWideChildExchangeCm.loss (Q:=Q) (r:=r)
          (f Q r) xs (sourceSet Q r) R.child 1 0 C (fun q s=>status resident rows q Q r s xs))
    (directBound : tapeMean u M (n+2) (fun Q r xs=>if direct Q r xs then 1 else 0)≤factor N*seed N)
    (harmonic : (∑ q : Child C,1/(q.val:ℝ))≤prices 0)
    (coefficient : 0≤prices 1 ∧ prices 1*sqrt (prices 0)≤factor N)
    (energy : ∀q : Child C,
      markedMean u M f (fun Q r (s : ZMod q.val) xs=>
        (w*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
          (sourceSet Q r) R.child 1 0 q.val s.val)^2)≤(prices 1/(q.val:ℝ))^2) :
    tapeMean u M (n+2) (fun Q r xs=>if keep Q r xs ∧ ¬Good (resident Q r xs) (.source p) (R::rows)
      then 1 else 0)≤factor N*(seed N+sqrt
        (RetimedWideSameFieldRecurrenceCm.mass (M:=M) u f (fun q : Child C=>q.val)
          (fun q=>status resident rows q.val))) := by
  let bad := status resident rows
  let family := fun q : Child C => q.val
  let load := fun (q : Child C) Q r (s : ZMod q.val) xs =>
    w*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
      (sourceSet Q r) R.child 1 0 q.val s.val
  let inherited := fun Q r xs => ∑q : Child C,∑s : ZMod q.val,
    if marked Q r (f Q r) s xs then if bad q.val Q r s xs then load q Q r s xs else 0 else 0
  let A := fun Q r xs => if direct Q r xs then (1:ℝ) else 0
  let T := fun Q r xs=>if keep Q r xs ∧ ¬Good (resident Q r xs) (.source p) (R::rows)
    then (1:ℝ) else 0
  have childPrime (q : ℕ) (hq : q∈C) : q.Prime := (Fact.out : (⟨q,hq⟩ : Child C).val.Prime)
  have comparison (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (xs : List (Option ℤ)) (len : xs.length=n+2) : T Q r xs≤A Q r xs+inherited Q r xs := by
    by_cases accepted : keep Q r xs
    · have directCost := pointwise Q hQ r hr xs len accepted
      have eq := RetimedWideChildExchangeCm.source (f Q r) xs (sourceSet Q r) R.child C
        (fun q s=>bad q Q r s xs) w len (complete Q r xs len accepted) childPrime (qcop Q hQ)
        qrough (anchor Q hQ r hr)
      have exactLoad :
          (∑q∈C,∑b∈range q,if marked Q r (f Q r) (b:ZMod q) xs then
            if bad q Q r (b:ZMod q) xs then w*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r)
              (f Q r) xs (sourceSet Q r) R.child 1 0 q b else 0 else 0)=inherited Q r xs := by
        unfold inherited
        rw [show (univ : Finset (Child C))=C.attach from univ_eq_attach _,←sum_attach]
        apply sum_congr rfl
        intro q _
        rw [←rangeSum]
        apply sum_congr rfl
        intro b hb
        simp only [load,ZMod.val_natCast_of_lt (mem_range.mp hb)]
      rw [eq,exactLoad] at directCost
      simpa only [T,accepted,true_and,A] using directCost
    · have priced : 0≤ inherited Q r xs := by
        unfold inherited
        apply sum_nonneg
        intro q _
        apply sum_nonneg
        intro s _
        have wload : 0≤load q Q r s xs := mul_nonneg w0 (Nat.cast_nonneg _)
        split <;> first | exact le_rfl | split <;> first | exact wload | exact le_rfl
      have a0 : 0≤A Q r xs := by unfold A; split <;> norm_num
      simpa only [T,accepted,false_and,ite_false] using add_nonneg a0 priced
  have paid := AuxiliaryCleanTape.mono u M (n+2) comparison
  rw [AuxiliaryCleanTape.add] at paid
  have cx : tapeMean u M (n+2) inherited=
      RetimedWideSameFieldRecurrenceCm.incoming (M:=M) u f family (fun q=>bad q.val) load := by
    unfold inherited RetimedWideSameFieldRecurrenceCm.incoming
    rw [AuxiliaryCleanTape.sum]
    exact sum_congr rfl (fun q _=>AuxiliaryCleanTape.marked u M f _)
  rw [cx] at paid
  have c := RetimedWideMarkedChildMassCm.weighted u f family (fun q=>bad q.val) load
    (prices 1) (prices 0) coefficient.1 harmonic energy
  have term : RetimedWideSameFieldRecurrenceCm.incoming (M:=M) u f family (fun q=>bad q.val) load≤
      factor N*sqrt (RetimedWideSameFieldRecurrenceCm.mass (M:=M) u f family (fun q=>bad q.val)) :=
    c.trans (mul_le_mul_of_nonneg_right coefficient.2 (sqrt_nonneg _))
  exact paid.trans ((add_le_add directBound term).trans_eq (by ring))

end WideReachedSourceLossCm

#print axioms WideReachedSourceLossCm.source
