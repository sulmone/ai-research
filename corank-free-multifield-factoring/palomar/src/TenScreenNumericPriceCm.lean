/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenNumericCm
import all TenScreenNumericCm

@[expose] public section

/-! The centered window initializer has a polynomial multitape cost in
the modulus bit width. It does not charge against the report scale. -/
noncomputable section
namespace TenScreenNumericPriceCm

open BitTape
open BitXCode (T num)
open BitYFeasible (Num Small)
open ConfigurablePrivateScreensCm (windowsTree)
open TenScreenNumericCm (Weight window)
open private TenScreenNumericCm.baseFast TenScreenNumericCm.bitCutFast TenScreenNumericCm.centreFast
  TenScreenNumericCm.radiusFast TenScreenNumericCm.quotaFast TenScreenNumericCm.scheduleFast
  from TenScreenNumericCm

set_option autoImplicit false

private theorem numeralWidth {f : ℕ → ℕ} (bounded : Num num Weight f) :
    Small Weight (fun N => TreeIO.width (num (f N))) :=
  (((Small.const 4).mul bounded.width).add (.const 1)).mono fun N => Genus.width_num (f N)

private theorem recordWidth (j : Fin 10) : Small Weight (fun N => TreeIO.width ((window N j).tree)) := by
  have difference := (TenScreenNumericCm.centreFast j).sub (TenScreenNumericCm.radiusFast j).num
  have lo := (difference.sub (.const 1)).power
  have hi := ((TenScreenNumericCm.centreFast j).add (TenScreenNumericCm.radiusFast j)).power
  have b := numeralWidth (TenScreenNumericCm.baseFast j)
  have t := numeralWidth (TenScreenNumericCm.bitCutFast j).power
  have l := numeralWidth lo
  have h := numeralWidth hi
  have q := numeralWidth (TenScreenNumericCm.quotaFast j).num
  have bound := (b.add (t.add (l.add (h.add q)))).add (.const 4)
  apply bound.mono
  intro N
  unfold ConfigurablePrivateScreensCm.Window.tree
  simp only [TenScreenNumericCm.window, TenScreenNumericCm.bottom, TenScreenNumericCm.top, TreeIO.pair_width]
  omega

private theorem listWidth (js : List (Fin 10)) :
    Small Weight (fun N => TreeIO.width (windowsTree (js.map (window N)))) := by
  induction js with
  | nil => exact Small.const 1
  | cons j js ih =>
    apply ((recordWidth j).add ih).add (.const 1) |>.mono
    intro N
    change TreeIO.width (.pair ((window N j).tree) (windowsTree (js.map (window N)))) ≤ _
    rw [TreeIO.pair_width]

theorem schedule_width :
    Small Weight (fun N => TreeIO.width (TenScreenNumericCm.schedule N)) := by
  have rows := listWidth (List.ofFn (fun j : Fin 10 => j))
  apply rows.mono
  intro N
  unfold TenScreenNumericCm.schedule
  rw [List.map_ofFn]
  exact le_rfl

theorem price_small : Small Weight TenScreenNumericCm.price :=
  TreeIO.small (b := fun _ => true) TenScreenNumericCm.code
    (numeralWidth ⟨Small.scale, BitYFeasible.Fast.input⟩) schedule_width
    (((Small.scale.add (.const 2)).pow (BitYSeed.exp TenScreenNumericCm.scheduleFast)).add (.const 2))

end TenScreenNumericPriceCm

#print axioms TenScreenNumericPriceCm.price_small
