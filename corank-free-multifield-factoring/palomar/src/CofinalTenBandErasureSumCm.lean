/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedTenMaskDebitCm
public import TenScreenGatePriceCm
public import TenScreenNumericSupplyCm

@[expose] public section

/-! Sum the normalized losses of all physically indexed Main bins under
the same reached field law. -/
noncomputable section
namespace CofinalTenBandErasureSumCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenReachedErasure (band)
open ReachedTenMaskDebitCm (normalizedLoss)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 7500000

theorem count : ∀ᶠ N : ℕ in atTop,Fintype.card (Bin N)≤N.size+1 := by
  filter_upwards [Wave3GPrivateTenBoxes.cutoffs,eventually_gt_atTop (0:ℕ)] with N cuts pos
  obtain ⟨_,sizes,inj⟩ := cuts
  have bound (i : Bin N) : i.2.val ≤ N.size := by
    have k := (sizes i).2
    rw [←TenScreenNumericSupplyCm.bits_agree pos] at k
    exact k.trans (TenScreenGatePriceCm.bitCut_le_size pos i.1)
  let coordinate : Bin N → Fin (N.size+1) :=
    fun i=>⟨i.2.val,Nat.lt_succ_of_le (bound i)⟩
  have one : Function.Injective coordinate := fun a b eq=>inj (congrArg Fin.val eq)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective coordinate one

theorem total :
    ∀ᶠ N : ℕ in atTop,∀ {Ω : Type*} (L : Law Ω) (lost : Ω→Bin N→ℕ→ℕ) (reference : Bin N→ℕ→ℝ),
      (∀ i : Bin N,L.mean (fun z=>∑ p∈band i,(lost z i p:ℝ)/(((band i).card:ℝ)*reference i p))≤
        (D N)^(-IntegerInputScales.B N)) →
      L.mean (normalizedLoss lost reference)≤4*(D N)^(2-IntegerInputScales.B N) := by
  filter_upwards [count,IntegerInputScales.geometry,eventually_gt_atTop (0:ℕ)] with N bins geo pos
  intro Ω L lost reference each
  have positive := zero_lt_one.trans_le geo.1
  have relation : log (N:ℝ)=D N*lam N :=
    (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have size : (N.size:ℝ)+1 ≤ 4*(D N)^2 := by
    have bits := logSize pos
    nlinarith only [bits,relation,mul_le_mul_of_nonneg_left geo.2.2.2.2 positive.le,
      one_le_pow₀ (n:=2) geo.1]
  have paidBins : (Fintype.card (Bin N):ℝ)≤4*(D N)^2 :=
    (by exact_mod_cast bins : _≤(N.size:ℝ)+1).trans size
  unfold normalizedLoss
  rw [L.mean_sum]
  calc
    _ ≤ ∑ _ : Bin N,(D N)^(-IntegerInputScales.B N) := sum_le_sum fun i _=>each i
    _ = (Fintype.card (Bin N):ℝ)*(D N)^(-IntegerInputScales.B N) := by simp
    _ ≤ (4*(D N)^2)*(D N)^(-IntegerInputScales.B N) :=
      mul_le_mul_of_nonneg_right paidBins (Real.rpow_nonneg positive.le _)
    _ = _ := by rw [mul_assoc,←Real.rpow_natCast,←Real.rpow_add positive,←sub_eq_add_neg]; norm_num

end CofinalTenBandErasureSumCm

#print axioms CofinalTenBandErasureSumCm.count
#print axioms CofinalTenBandErasureSumCm.total
