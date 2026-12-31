/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateClassCallCm
public import PrivateSharedBootCm
public import Batteries.Tactic.OpenPrivate
import all PrivateSharedBootCm

public section

/-! The first shared draw uses the same actual raw-array precision as
all later private slots. -/
noncomputable section
namespace NumericPrivateSharedBootCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps)
open PrivateSharedBootCm (input output)
open private prepare commit prepare_call commit_call from PrivateSharedBootCm

def block := Suspend.step prepare commit NumericPrivateClassCallCm.block

theorem run {N raw : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (ctx : T) (caps : Caps) {coins tail : List Bool} {I : Option (Reduced N)}
    (margin : BitXUncut.margin N ≤ tail.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw N coins = (I, tail)) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (TreeIO.state (input N raw ctx caps) true)
        (TreeIO.state (output ctx caps I) I.isSome) used work := by
  obtain ⟨used, split, draw⟩ := NumericPrivateClassCallCm.run rh grh odd margin sample
  exact ⟨used, _, split, Suspend.go (prepare_call N raw ctx caps) draw (commit_call N raw ctx caps I)⟩

end NumericPrivateSharedBootCm

#print axioms NumericPrivateSharedBootCm.run
