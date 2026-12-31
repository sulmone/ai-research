/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedConditionalCountCm

@[expose] public section

/-! Expose the center of the actual ordinary marked count
from its proxy first moment and signed residual square. -/
noncomputable section
namespace MainMarkedOrdinaryCenterCm

open Real OriginalSignedRootTape OriginalMainProxyMoment
open OriginalUniformBandMix (rootMeanMono rootMeanConst)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000

theorem center {d j σ : ℕ} (E : Set (Fin d→ℤ)) (jp : 0 < j) (sp : 0 < σ)
    (ep : 0 < finiteMass j σ E) {S : ℝ} (Sp : 0 < S)
    (Z A F : (Fin d→ℤ)→ℝ) (decomp : ∀a,Z a=A a+F a)
    (proxy : finiteMean j σ E (fun a => |A a/S-1|) ≤ 1/64)
    (residual : finiteMean j σ E (fun a => (F a/S)^2) ≤ 1/1024) :
    let μ := finiteMean j σ E Z
    (15/16:ℝ)*S ≤ μ ∧ μ ≤ (17/16:ℝ)*S := by
  intro μ
  let u := fun a : Fin d→ℤ => Z a/S-1
  let b := fun a : Fin d→ℤ => |F a/S|
  let c := fun a : Fin d→ℤ => |A a/S-1|
  have eq : finiteMean j σ E u=μ/S-1 := by
    have f : u=(fun a=>(1/S)*Z a+(-1)) := by funext a; dsimp only [u]; ring
    rw [f,rootMeanAdd,rootMeanConst E ep,rootMeanScale]
    change (1/S)*μ+(-1)=μ/S-1
    ring
  have tr (a : Fin d→ℤ) : |u a| ≤ b a+c a := by
    have p : u a=F a/S+(A a/S-1) := by dsimp only [u]; rw [decomp]; ring
    rw [p]
    exact abs_add_le _ _
  have bBound : finiteMean j σ E b ≤ 1/32 := by
    have per (a : Fin d→ℤ) : b a ≤ 1/64+16*(F a/S)^2 := by
      have sq := sq_nonneg (4*b a-1/8)
      have ex : (b a)^2=(F a/S)^2 := sq_abs _
      nlinarith only [sq,ex]
    have m := rootMeanMono sp jp E ep.le per
    rw [rootMeanAdd,rootMeanConst E ep,rootMeanScale] at m
    linarith only [m,residual]
  have absU : finiteMean j σ E (fun a=>|u a|) ≤ 1/16 := by
    have α := rootMeanMono sp jp E ep.le tr
    rw [rootMeanAdd] at α
    change finiteMean j σ E c ≤ 1/64 at proxy
    linarith only [α,bBound,proxy]
  have cmp := rootMeanMono sp jp E ep.le (fun a=>le_abs_self (u a))
  have cmp' := rootMeanMono sp jp E ep.le (f:=fun a=>(-1:ℝ)*u a) (g:=fun a=>|u a|)
    (fun a=>by simpa only [neg_one_mul] using neg_le_abs (u a))
  rw [eq] at cmp
  rw [rootMeanScale,eq] at cmp'
  refine ⟨(le_div_iff₀ Sp).mp ?_,(div_le_iff₀ Sp).mp ?_⟩ <;> linarith only [cmp,cmp',absU]

end MainMarkedOrdinaryCenterCm

#print axioms MainMarkedOrdinaryCenterCm.center
