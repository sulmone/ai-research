/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideRetimedDebitCm
public import AuxiliaryChildDebit
public import Batteries.Tactic.OpenPrivate
import all AuxiliaryChildDebit
import all LateAuxiliarySourceSupply

@[expose] public section

/-! The physical marked-child integral retains its suffix failure
mask until the same-field second moment has paid it. -/
noncomputable section
namespace RetimedWideMarkedChildMassCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryChildDebit (Mask childMass massNonneg)
open LateAuxiliaryRowDebit (factor seed)
open LateAuxiliarySourceSupply (majorant)
open private price from LateAuxiliarySourceSupply
open scoped Classical BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6700000

theorem masked {n q M : ℕ} [NeZero q] (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : Mask q)
    (load : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) (C : ℝ) (C0 : 0≤C)
    (energy : markedMean u M f (fun Q r s xs=>(load Q r s xs)^2)≤(C/(q:ℝ))^2) :
    markedMean u M f (fun Q r s xs=>if bad Q r s xs then load Q r s xs else 0)≤
      (C/(q:ℝ))*sqrt (childMass (M:=M) u f bad) := by
  let t := (C/(q:ℝ))/125
  have t0 : 0≤t := div_nonneg (div_nonneg C0 (Nat.cast_nonneg _)) (by norm_num)
  have eq : 125*t=C/(q:ℝ) := by unfold t; ring
  have cost := AuxiliaryChildDebit.masked u f bad load load t0 (by norm_num : (0:ℝ)≤1)
    (fun _ _ _ _ _ _ _ => by rw [one_mul]) (eq.symm ▸ energy)
  simpa only [one_mul,eq] using cost

theorem weighted {ι : Type} [Fintype ι] {n M : ℕ} (u : Sampler)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (q : ι→ℕ) [∀ i, NeZero (q i)] (bad : (i : ι)→Mask (q i))
    (load : (i : ι)→ℕ→ℕ→ZMod (q i)→List (Option ℤ)→ℝ)
    (C H : ℝ) (C0 : 0≤C)
    (harmonic : (∑ i,1/(q i:ℝ))≤H)
    (energy : ∀ i,markedMean u M f (fun Q r s xs=>(load i Q r s xs)^2)≤(C/(q i:ℝ))^2) :
    (∑ i,markedMean u M f (fun Q r s xs=>if bad i Q r s xs then load i Q r s xs else 0)) ≤
      C*sqrt H*sqrt (∑ i,childMass (M:=M) u f (bad i)/(q i:ℝ)) := by
  let E := fun i => childMass (M:=M) u f (bad i)
  let a := fun i => 1/(q i:ℝ)
  let b := fun i => E i/(q i:ℝ)
  have E0 (i : ι) : 0≤E i := massNonneg u f (bad i)
  have a0 (i : ι) : 0≤a i := one_div_nonneg.mpr (Nat.cast_nonneg _)
  have b0 (i : ι) : 0≤b i := div_nonneg (E0 i) (Nat.cast_nonneg _)
  have points := sum_le_sum (s:=(univ : Finset ι)) (fun i _=>masked u f (bad i) (load i) C C0 (energy i))
  have swap (i : ι) : (C/(q i:ℝ))*sqrt (E i)=C*(sqrt (a i)*sqrt (b i)) := by
    have qp : 0<(q i:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    rw [←sqrt_mul (a0 i)]
    dsimp only [a,b]
    rw [div_mul_div_comm,one_mul,←pow_two,sqrt_div (E0 i),sqrt_sq qp.le]
    ring
  change (∑ i,markedMean u M f (fun Q r s xs=>if bad i Q r s xs then load i Q r s xs else 0))≤
    ∑ i,(C/(q i:ℝ))*sqrt (E i) at points
  simp_rw [swap] at points
  rw [←mul_sum] at points
  have schwarz := Real.sum_sqrt_mul_sqrt_le univ a0 b0
  have cap := mul_le_mul_of_nonneg_right (sqrt_le_sqrt harmonic) (sqrt_nonneg (∑ i,b i))
  exact points.trans ((mul_le_mul_of_nonneg_left (schwarz.trans cap) C0).trans_eq (by ring))

theorem recurrence (depth : ℕ) {T : ℝ} (Tp : 0<T) :
    ∀ᶠ N : ℕ in atTop,∀ mass : ℕ→ℝ, mass 0≤0 → (∀ i,0≤mass i) →
      (∀ i<depth+1, mass (i+1)≤mass i+factor N*(seed N+sqrt (mass i))) →
      mass (depth+1)≤(D N)^(-T) := by
  filter_upwards [price depth Tp,WideRetimedDebitCm.eventual depth Tp,IntegerInputScales.geometry] with
    N priceAt solve scale
  intro mass zero nonnegative step
  have cost : 1≤factor N := one_le_pow₀ (n:=144) scale.1
  have seed0 : 0≤seed N := rpow_nonneg (zero_le_one.trans scale.1) _
  have localStep (i : ℕ) (hi : i<depth+1) (small : mass i≤1) :
      mass (i+1)≤(2*factor N)*(seed N+sqrt (mass i)) := by
    have root : mass i≤sqrt (mass i) := by
      have q := mul_le_of_le_one_right (nonnegative i) small
      have r : sqrt ((mass i)^2)≤sqrt (mass i) := sqrt_le_sqrt (by simpa only [pow_two] using q)
      rwa [sqrt_sq (nonnegative i)] at r
    have enlarged : mass i≤factor N*(seed N+sqrt (mass i)) :=
      root.trans ((le_add_of_nonneg_left seed0).trans
        (le_mul_of_one_le_left (add_nonneg seed0 (sqrt_nonneg _)) cost))
    exact (step i hi).trans ((add_le_add enlarged le_rfl).trans_eq (by ring))
  have invariant : ∀ i≤depth, mass i≤1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have bound := WideRetimedDebitCm.iteration N i mass zero
        (fun j hj=>localStep j (hj.trans_le (hi.trans (Nat.le_succ depth))) (ih j hj (hj.le.trans hi)))
      exact bound.trans (priceAt i hi).1
  exact solve mass zero (fun i hi=>localStep i hi (invariant i (Nat.lt_succ_iff.mp hi)))

end RetimedWideMarkedChildMassCm

#print axioms RetimedWideMarkedChildMassCm.weighted
#print axioms RetimedWideMarkedChildMassCm.recurrence
