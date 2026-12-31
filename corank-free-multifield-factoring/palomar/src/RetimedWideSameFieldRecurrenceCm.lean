/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideMarkedChildMassCm

@[expose] public section

/-! A finite sequence of reached rooted-child masks on one resident
field law. The incoming energy is the only analytic child-load premise. -/
noncomputable section
namespace RetimedWideSameFieldRecurrenceCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryChildDebit (Mask childMass massNonneg)
open LateAuxiliaryRowDebit (factor seed)
open scoped Classical BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6100000

def mass {ι : Type} [Fintype ι] {n M : ℕ} (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (q : ι→ℕ)
    [∀ j,NeZero (q j)] (bad : (j : ι)→Mask (q j)) : ℝ :=
  ∑ j,childMass (M:=M) u f (bad j)/(q j:ℝ)

def incoming {ι : Type} [Fintype ι] {n M : ℕ} (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (q : ι→ℕ) [∀ j,NeZero (q j)]
    (bad : (j : ι)→Mask (q j)) (load : (j : ι)→ℕ→ℕ→ZMod (q j)→List (Option ℤ)→ℝ) : ℝ :=
  ∑ j,markedMean u M f (fun Q r s xs=>if bad j Q r s xs then load j Q r s xs else 0)

theorem eventual {ι : ℕ→Type} [∀ i,Fintype (ι i)] (q : (i : ℕ)→ι i→ℕ)
    [∀ i j,NeZero (q i j)] (depth : ℕ) {T : ℝ} (Tp : 0<T) :
    ∀ᶠ N : ℕ in atTop,∀ n M : ℕ,∀ (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      ∀ bad : (i : ℕ)→(j : ι i)→Mask (q i j),
      ∀ load : (i : ℕ)→(j : ι i)→ℕ→ℕ→ZMod (q i j)→List (Option ℤ)→ℝ,
      ∀ C H : ℕ→ℝ,
      mass (M:=M) u f (q 0) (bad 0)≤0 →
      (∀ i<depth+1,0≤C i ∧ (∑j,1/(q i j:ℝ))≤H i ∧ C i*sqrt (H i)≤factor N) →
      (∀ i<depth+1,∀ j,
        markedMean u M f (fun Q r s xs=>(load i j Q r s xs)^2)≤(C i/(q i j:ℝ))^2) →
      (∀ i<depth+1, mass (M:=M) u f (q (i+1)) (bad (i+1))≤
        mass (M:=M) u f (q i) (bad i)+factor N*seed N+
          incoming (M:=M) u f (q i) (bad i) (load i)) →
      mass (M:=M) u f (q (depth+1)) (bad (depth+1))≤(D N)^(-T) := by
  filter_upwards [RetimedWideMarkedChildMassCm.recurrence depth Tp] with N solve
  intro n M u f bad load C H zero harmonic energy debit
  let B := fun i => mass (M:=M) u f (q i) (bad i)
  have nonnegative (i : ℕ) : 0≤B i :=
    sum_nonneg (fun j _=>div_nonneg (massNonneg u f (bad i j)) (Nat.cast_nonneg _))
  apply solve B zero nonnegative
  intro i hi
  obtain ⟨C0,H0,coef⟩ := harmonic i hi
  have price := RetimedWideMarkedChildMassCm.weighted (M:=M) u f (q i) (bad i) (load i)
    (C i) (H i) C0 H0 (energy i hi)
  have cap : incoming (M:=M) u f (q i) (bad i) (load i)≤factor N*sqrt (B i) :=
    price.trans (mul_le_mul_of_nonneg_right coef (sqrt_nonneg _))
  exact (debit i hi).trans ((add_le_add le_rfl cap).trans_eq (by ring))

end RetimedWideSameFieldRecurrenceCm

#print axioms RetimedWideSameFieldRecurrenceCm.eventual
