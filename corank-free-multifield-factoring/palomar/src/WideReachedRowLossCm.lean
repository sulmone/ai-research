/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedSuffixDebitCm
public import RetimedWideChildExchangeCm
public import RetimedWideMarkedChildMassCm

@[expose] public section

/-! Read the new-row failure debit on the actual decoded word and
reindex each lost hit to the marked state of the looked-up child. -/
noncomputable section
namespace WideReachedRowLossCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryScheduleBounds (intervalPrimes octaveSum)
open AuxiliaryRowRecurrence (term termEq State)
open AuxiliaryChildDebit (childMass)
open AuxiliaryCleanTape (tapeMean rangeSum)
open AuxiliaryIncomingReferenceBudget (band)
open BitAuxiliaryNumberSchedule (Frame)
open WideReachedSuffixDebitCm (Resident status rowStatus added)
open LateAuxiliaryRowDebit (factor seed)
open FieldIncidences (Point)
open scoped Classical BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9500000

private theorem readParents {n M : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (J : Finset ℕ) (bad : State) :
    tapeMean u M (n+2) (fun Q r xs=>∑ k∈J, ∑ l∈band k,∑ a∈range l,
      if marked Q r (f Q r) (a:ZMod l) xs then
        if bad l Q r (a:ZMod l) xs then 1/(l:ℝ) else 0
      else 0)=∑ k∈J,∑ l∈band k,term (M:=M) u f bad l := by
  rw [AuxiliaryCleanTape.sum]
  apply sum_congr rfl
  intro k _
  rw [AuxiliaryCleanTape.sum]
  apply sum_congr rfl
  intro l hl
  let _ : Fact l.Prime := ⟨(mem_filter.mp hl).2⟩
  have eq (s : ZMod l) (Q r : ℕ) (xs : List (Option ℤ)) :
      (if bad l Q r s xs then 1/(l:ℝ) else 0)=(1/(l:ℝ))*(if bad l Q r s xs then 1 else 0) := by
    split <;> simp
  have range (Q r : ℕ) (xs : List (Option ℤ)) :
      (∑ a∈range l,if marked Q r (f Q r) (a:ZMod l) xs then
        if bad l Q r (a:ZMod l) xs then 1/(l:ℝ) else 0 else 0)=
      ∑ s : ZMod l,if marked Q r (f Q r) s xs then if bad l Q r s xs then 1/(l:ℝ) else 0 else 0 :=
    rangeSum l (fun s : ZMod l => if marked Q r (f Q r) s xs then
      if bad l Q r s xs then 1/(l:ℝ) else 0 else 0)
  simp_rw [range]
  rw [AuxiliaryCleanTape.marked,termEq]
  simp_rw [eq]
  rw [scaleOnMarks,childMass]
  ring

abbrev Child (C : Finset ℕ) := (C : Type)

theorem internal {N n M e e₀ : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (resident : Resident N) (R : Frame) (rows : List Frame) (C : Finset ℕ)
    [∀ q : Child C,Fact q.val.Prime]
    (sourceSet : ℕ→ℕ→Finset Point) (w : ℕ→ℕ→ℝ)
    (direct : State) (prices : ℕ→ℝ)
    (lower : R.child=2^e) (upper : R.parent=2^e₀) (cuts : e≤e₀)
    (anchor : ∀Q∈fieldPrimes M,∀ r∈offsets M,FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ))
    (qcop : ∀Q∈fieldPrimes M,∀ q∈C,Q.Coprime q)
    (qrough : ∀ q∈C,¬q∣N)
    (w0 : ∀ k∈Ico e e₀,∀ l∈band k,0≤w k l)
    (localDebit : ∀Q∈fieldPrimes M,∀ r∈offsets M,∀ xs : List (Option ℤ),xs.length=n+2 →
      ∀ k∈Ico e e₀,∀ l∈band k,∀ a∈range l,
        marked Q r (f Q r) (a:ZMod l) xs →
        (if rowStatus resident R rows l Q r (a:ZMod l) xs then 1/(l:ℝ) else 0)≤
          (if direct l Q r (a:ZMod l) xs then 1/(l:ℝ) else 0)+w k l*
          RetimedWideChildExchangeCm.loss (Q:=Q) (r:=r) (f Q r) xs (sourceSet Q r) R.child l a C
            (fun q s=>status resident rows q Q r s xs))
    (directBound : (∑k∈Ico e e₀,∑ l∈band k,term (M:=M) u f direct l)≤factor N*seed N)
    (harmonic : (∑q : Child C,1/(q.val:ℝ))≤prices 0)
    (coefficient : 0≤prices 1 ∧ prices 1*sqrt (prices 0)≤factor N)
    (energy : ∀ (q : Child C),
      markedMean u M f (fun Q r (s : ZMod q.val) xs=>
        (∑k∈Ico e e₀,∑ l∈band k,∑ a∈range l,
          w k l*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
            (sourceSet Q r) R.child l a q.val s.val)^2)≤(prices 1/(q.val:ℝ))^2) :
    added (M:=M) u f resident R rows≤factor N*(seed N+sqrt
      (RetimedWideSameFieldRecurrenceCm.mass (M:=M) u f (fun q : Child C=>q.val)
        (fun q=>status resident rows q.val))) := by
  let J := Ico e e₀
  let bad := status resident rows
  let family := fun q : Child C => q.val
  let D := fun Q r xs=>∑k∈J,∑ l∈band k,∑ a∈range l,
    if marked Q r (f Q r) (a:ZMod l) xs then if direct l Q r (a:ZMod l) xs then 1/(l:ℝ) else 0 else 0
  let T := fun Q r xs=>∑k∈J,∑ l∈band k,∑ a∈range l,
    if marked Q r (f Q r) (a:ZMod l) xs then
      if rowStatus resident R rows l Q r (a:ZMod l) xs then 1/(l:ℝ) else 0 else 0
  let load := fun (q : Child C) Q r (s : ZMod q.val) xs=>∑k∈J,∑ l∈band k,∑ a∈range l,
    w k l*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
      (sourceSet Q r) R.child l a q.val s.val
  let inherited := fun Q r xs => ∑q : Child C,∑s : ZMod q.val,
    if marked Q r (f Q r) s xs then if bad q.val Q r s xs then load q Q r s xs else 0 else 0
  have childPrime (q : ℕ) (hq : q∈C) : q.Prime := (Fact.out : (⟨q,hq⟩ : Child C).val.Prime)
  have comparison (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (xs : List (Option ℤ)) (len : xs.length=n+2) : T Q r xs ≤ D Q r xs+inherited Q r xs := by
    let A := fun (k l a : ℕ) => if marked Q r (f Q r) (a:ZMod l) xs then
      w k l*RetimedWideChildExchangeCm.loss (Q:=Q) (r:=r) (f Q r) xs (sourceSet Q r) R.child l a C
        (fun q s=>bad q Q r s xs) else 0
    have first (k : ℕ) (hk : k∈J) (l : ℕ) (hl : l∈band k) (a : ℕ) (ha : a∈range l) :
        (if marked Q r (f Q r) (a:ZMod l) xs then if rowStatus resident R rows l Q r (a:ZMod l) xs then
          1/(l:ℝ) else 0 else 0)≤
        (if marked Q r (f Q r) (a:ZMod l) xs then if direct l Q r (a:ZMod l) xs then
          1/(l:ℝ) else 0 else 0)+A k l a := by
      by_cases mark : marked Q r (f Q r) (a:ZMod l) xs
      · simpa only [A,bad,ite_eq_left mark] using localDebit Q hQ r hr xs len k hk l hl a ha mark
      · simp only [A,ite_eq_right mark,add_zero,le_refl]
    have paid := sum_le_sum (s:=J) (fun k hk=>sum_le_sum (s:=band k) (fun l hl=>
      sum_le_sum (s:=range l) (fun a ha=>first k hk l hl a ha)))
    simp only [sum_add_distrib] at paid
    apply paid.trans
    apply add_le_add le_rfl
    let B := fun (k q s : ℕ) => if marked Q r (f Q r) (s:ZMod q) xs then
      if bad q Q r (s:ZMod q) xs then ∑ l∈band k,∑ a∈range l,
        w k l*RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
          (sourceSet Q r) R.child l a q s
      else 0 else 0
    have b := sum_le_sum (s:=J) (fun k hk=>
      RetimedWideChildExchangeCm.internal (f Q r) xs (sourceSet Q r) R.child (band k) C
        (fun q s=>bad q Q r s xs) (w k) (w0 k hk) len childPrime (qcop Q hQ) qrough (anchor Q hQ r hr))
    change _≤∑ k∈J,∑ q∈C,∑ s∈range q,B k q s at b
    apply b.trans_eq
    rw [sum_comm]
    have swap : (∑q∈C,∑k∈J,∑s∈range q,B k q s)=∑q∈C,∑s∈range q,∑k∈J,B k q s :=
      sum_congr rfl (fun _ _=>sum_comm)
    rw [swap]
    unfold inherited
    rw [show (univ : Finset (Child C))=C.attach from univ_eq_attach _,
      ←sum_attach C (fun q=>∑s∈range q,∑k∈J,B k q s)]
    apply sum_congr rfl
    intro q _
    rw [←rangeSum]
    apply sum_congr rfl
    intro s hs
    dsimp only [load]
    rw [ZMod.val_natCast_of_lt (mem_range.mp hs)]
    by_cases mark : marked Q r (f Q r) (s:ZMod q.val) xs
    · by_cases failed : bad q.val Q r (s:ZMod q.val) xs
      · simp only [B,ite_eq_left mark,ite_eq_left failed]
      · simp only [B,ite_eq_left mark,ite_eq_right failed,sum_const_zero]
    · simp only [B,ite_eq_right mark,sum_const_zero]
  have paid := AuxiliaryCleanTape.mono u M (n+2) comparison
  rw [AuxiliaryCleanTape.add] at paid
  have tx : tapeMean u M (n+2) T=added (M:=M) u f resident R rows := by
    unfold T added
    rw [lower,upper,←octaveSum cuts]
    exact readParents u f J (rowStatus resident R rows)
  have dx : tapeMean u M (n+2) D≤factor N*seed N := (readParents u f J direct).le.trans directBound
  have cx : tapeMean u M (n+2) inherited=
      RetimedWideSameFieldRecurrenceCm.incoming (M:=M) u f family (fun q=>bad q.val) load := by
    unfold inherited RetimedWideSameFieldRecurrenceCm.incoming
    rw [AuxiliaryCleanTape.sum]
    exact sum_congr rfl (fun q _=>AuxiliaryCleanTape.marked u M f _)
  rw [tx,cx] at paid
  have c := RetimedWideMarkedChildMassCm.weighted u f family (fun q=>bad q.val) load
    (prices 1) (prices 0) coefficient.1 harmonic energy
  have term : RetimedWideSameFieldRecurrenceCm.incoming (M:=M) u f family (fun q=>bad q.val) load ≤
      factor N*sqrt (RetimedWideSameFieldRecurrenceCm.mass (M:=M) u f family (fun q=>bad q.val)) :=
    c.trans (mul_le_mul_of_nonneg_right coefficient.2 (sqrt_nonneg _))
  exact paid.trans ((add_le_add dx term).trans_eq (by ring))

end WideReachedRowLossCm

#print axioms WideReachedRowLossCm.internal
