/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedCofinalLevelCm
public import MainCofinalResidentMountCm
public import Batteries.Tactic.OpenPrivate
import all MainCofinalResidentMountCm

public section

/-! Install the reached corrected level output and ordinary floor
packet on the same coefficient and probe record. -/
noncomputable section
namespace MainMarkedResidentInstallCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open MainSettledSettingCm (carry)
open MainCofinalResidentMountCm (resident)
open MainActualResidentDispatchCm (numerals Bound)
open MainResidentFloorDispatchCm (stored floorPacket)
open MainMarkedLevelTapeCm (selector)
open MainLevelTapeNumbersCm (Input config B)
open MainRetimedMarkedReserveCm (plan)
open private finish from MainCofinalResidentMountCm

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

def program : T := .pair finish .nil

theorem counted (data former probes numeric floor : T) :
    Call program (.pair (carry data former probes) (.pair numeric floor))
      (.pair (carry data numeric (.pair probes floor)) (.bit true)) 55 := by
  apply Call.body
  let request := T.pair (carry data former probes) (.pair numeric floor)
  have x : Within .arg (.pair request program) request 2 := .arg
  have f := x.left
  exact ((f.left.mk (f.right.left.mk (x.right.left.mk (f.right.right.right.mk x.right.right)))).mk
    Within.literal).mono (by decide)

theorem installed {k : ℕ} (s : Input) (a : Setting k s.N) (former probes tag : T)
    (key : a.key=carry a.data former probes) :
    let c := plan s.N (B s)
    let marked := resident a (numerals c tag (selector (config s))) (stored c probes)
    Call program (.pair a.key (.pair (numerals c tag (selector (config s))) (floorPacket c)))
      (.pair marked.key (.bit true)) 55 ∧ Bound c marked tag (selector (config s)) (stored c probes) := by
  intro c marked
  refine ⟨?_,rfl⟩
  rw [key]
  exact counted a.data former probes (numerals c tag (selector (config s))) (floorPacket c)

end MainMarkedResidentInstallCm

#print axioms MainMarkedResidentInstallCm.installed
