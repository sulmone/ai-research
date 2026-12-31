/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedCofinalLevelCm
public import MainCofinalResidentMountCm
public import MainMarkedResidentInstallCm
public import Batteries.Tactic.OpenPrivate
import all MainCofinalResidentMountCm

public section

/-! Install the corrected marked level selector on the same saved
cofinal query and settled Main field, keeping the reached probes. -/
noncomputable section
namespace MainMarkedCofinalMountCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open ProbePlanNumbersCm (Query saved)
open MainCofinalLevelMountCm (query)
open MainLevelTapeNumbersCm (B config)
open MainRetimedMarkedReserveCm (plan)
open MainMarkedLevelTapeCm (selector)
open MainSettledSettingCm (carry)
open MainActualResidentDispatchCm (numerals Bound)
open MainResidentFloorDispatchCm (stored floorPacket)
open MainCofinalResidentMountCm (resident)
open MainMarkedCofinalLevelCm (tableProgram tableFare levels)
open private savedHeader finish from MainCofinalResidentMountCm

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 5700000

variable {k : ℕ}

private def start (tableCode floorCode : T) : T :=
  let req := T.arg.snd
  let numeric := (T.app (.literal tableCode) req).fst
  let header := savedHeader req.snd
  let floor := T.app (.literal floorCode) (header.mk (.literal (num 1)))
  T.app (.lam finish) (T.arg.fst.mk (numeric.mk floor))

private def combine (tableCode floorCode : T) : T := .pair (start tableCode floorCode) .nil

def program : T := combine tableProgram MainActualFloorPacketCm.program

@[expose] def fare (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) :=
  tableFare q a b positive lo+MainActualFloorPacketCm.fare (query q a b positive lo)+100

private theorem combined (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) (tail tag : T)
    (tableCode floorCode data former probes numeric floorData : T) {tableCost floorCost : ℕ}
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail))
    (tableCall : Call tableCode (.pair tag (saved q)) (.pair numeric (.bit true)) tableCost)
    (floorCall : Call floorCode (.pair (config (query q a b positive lo)) (num 1)) floorData floorCost) :
    Call (combine tableCode floorCode) (.pair (carry data former probes) (.pair tag (saved q)))
      (.pair (carry data numeric (.pair probes floorData)) (.bit true)) (tableCost+floorCost+100) := by
  let s := query q a b positive lo
  apply Call.body
  let entry := T.pair (carry data former probes) (.pair tag (saved q))
  let env := T.pair entry (combine tableCode floorCode)
  have x : Within .arg env entry 2 := .arg
  have source := x.right.right
  have rates₀ := source.right.right.right.snd.fst
  change Within _ _ q.tail.right.left _ at rates₀
  rw [rates] at rates₀
  have binary : Within (savedHeader T.arg.snd.snd) env (config s) _ :=
    source.left.mk (rates₀.left.mk rates₀.right.left)
  have numerical := tableCall.run Within.literal x.right
  have floor := floorCall.run Within.literal (binary.mk (Within.literal (y:=num 1)))
  let values := T.pair numeric floorData
  let request := T.pair (carry data former probes) values
  let next := BitTape.TreeIO.frame finish request env
  have arg : Within .arg next request 2 := .arg
  have f := arg.left
  have result : Within finish next (.pair (carry data numeric (.pair probes floorData)) (.bit true)) _ :=
    ((f.left.mk (f.right.left.mk (arg.right.left.mk (f.right.right.right.mk arg.right.right)))).mk Within.literal)
  exact (Within.app Within.lam (x.left.mk (numerical.left.mk floor)) result).mono (by omega)

private theorem markedFloor (N : ℕ) (floor : ℚ) : (plan N floor).floor=floor := by
  unfold plan MainTenQuotaNumeralsCm.numbered
  rfl

private theorem legacyFloor (N : ℕ) (floor : ℚ) :
    (MainRetimedCutRecurrenceCm.plan N floor).floor=floor := by
  unfold MainRetimedCutRecurrenceCm.plan MainTenQuotaNumeralsCm.numbered
  rfl

private theorem floorPacket_agreement (N : ℕ) (floor : ℚ) :
    floorPacket (MainRetimedCutRecurrenceCm.plan N floor)=floorPacket (plan N floor) := by
  unfold floorPacket
  simp only [legacyFloor,markedFloor]

private theorem floorCall (s : MainLevelTapeNumbersCm.Input) :
    Call MainActualFloorPacketCm.program (MainLevelTapeNumbersCm.input s) (floorPacket (plan s.N (B s)))
      (MainActualFloorPacketCm.fare s) := by
  have eq := floorPacket_agreement s.N (B s)
  exact eq ▸ MainActualFloorPacketCm.computed s

private theorem assemble (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (tail tag data former probes : T) (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail)) :
    let s := query q a b positive lo
    let c := plan s.N (B s)
    let numeric := numerals c tag (selector (config s))
    Call program (.pair (carry data former probes) (.pair tag (saved q)))
      (.pair (carry data numeric (stored c probes)) (.bit true)) (fare q a b positive lo) := by
  intro s c numeric
  have table := levels q a b positive lo tail tag rates
  have flooring : Call MainActualFloorPacketCm.program (.pair (config s) (num 1)) (floorPacket c)
      (MainActualFloorPacketCm.fare s) := floorCall s
  exact combined q a b positive lo tail tag tableProgram MainActualFloorPacketCm.program
    data former probes numeric (floorPacket c) rates table flooring

theorem mounted (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) (tail tag former probes : T)
    (field : Setting k q.N) (bond : field.key=carry field.data former probes)
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail)) :
    let s := query q a b positive lo
    let c := plan q.N (B s)
    let key := resident field (numerals c tag (selector (config s))) (stored c probes)
    Call program (.pair field.key (.pair tag (saved q))) (.pair key.key (.bit true)) (fare q a b positive lo) ∧
      Bound c key tag (selector (config s)) (stored c probes) := by
  intro s c key
  have proof := assemble q a b positive lo tail tag field.data former probes rates
  have binding := (MainMarkedResidentInstallCm.installed s field former probes tag bond).2
  exact ⟨bond.symm ▸ proof,binding⟩

end MainMarkedCofinalMountCm

#print axioms MainMarkedCofinalMountCm.mounted
