/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainColumnVolume
public import PrivateSurplusRateCm
public import PrivateLedgerColumnCm

@[expose] public section

/-! Pay the two terminal fields from their actual degree and prime
count. A strict margin on the remaining columns buys the row surplus. -/
noncomputable section
namespace CofinalColumnVolumeCm

open Filter BitYBackend

set_option maxRecDepth 22500
set_option maxHeartbeats 3400000

def terminal (δ : ℝ) (B : ℚ) (N : ℕ) :=
  (ActualFieldDegree.degree δ N+1)*Nat.primeCounting (LatePrivateCutoffs.units B N)

theorem count {X : ℕ → Type} {B : ℚ} {δ wide restRate : ℝ} {others columns : Cost X}
    (Bpos : 0 < (B:ℝ)) (mainDegree : 0 < δ) (wideDegree : 0 < wide)
    (envelope : Rate restRate others) (reserve : restRate < (B:ℝ))
    (support : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      columns N x ≤ terminal δ B N + terminal wide B N + others N x) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, columns N x ≤ LatePrivateCutoffs.units B N := by
  have rest : Rate restRate (fun N x => 4*others N x) := (Rate.c 4).left envelope
  filter_upwards [
    Wave3GMainColumnVolume.main_small mainDegree Bpos (1/4) (by norm_num),
    Wave3GMainColumnVolume.main_small wideDegree Bpos (1/4) (by norm_num),
    PrivateSurplusRateCm.columns rest reserve, support] with N main widePrice other total
  intro x
  have mainBound : 4*terminal δ B N ≤ LatePrivateCutoffs.units B N := by
    unfold terminal
    exact_mod_cast (show (4:ℝ)*((((ActualFieldDegree.degree δ N+1)*
      Nat.primeCounting (LatePrivateCutoffs.units B N)):ℕ):ℝ) ≤ LatePrivateCutoffs.units B N by
      linarith only [main])
  have wideBound : 4*terminal wide B N ≤ LatePrivateCutoffs.units B N := by
    unfold terminal
    exact_mod_cast (show (4:ℝ)*((((ActualFieldDegree.degree wide N+1)*
      Nat.primeCounting (LatePrivateCutoffs.units B N)):ℕ):ℝ) ≤ LatePrivateCutoffs.units B N by
      linarith only [widePrice])
  have paid := other x
  exact (total x).trans (by omega)

theorem retained {X : ℕ → Type} {B : ℚ} {δ wide restRate : ℝ} {others columns retainedRows : Cost X}
    (Bpos : 0 < (B:ℝ)) (mainDegree : 0 < δ) (wideDegree : 0 < wide)
    (envelope : Rate restRate others) (reserve : restRate < (B:ℝ))
    (support : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      columns N x ≤ terminal δ B N + terminal wide B N + others N x)
    (kept : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 32*LatePrivateCutoffs.units B N ≤ retainedRows N x) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, 32*columns N x ≤ retainedRows N x := by
  filter_upwards [count Bpos mainDegree wideDegree envelope reserve support,kept] with N actual live
  exact fun x => (Nat.mul_le_mul_left 32 (actual x)).trans (live x)

end CofinalColumnVolumeCm

#print axioms CofinalColumnVolumeCm.retained
