/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowChronologicalGroupFramesCm
public import Batteries.Tactic.OpenPrivate
public import NarrowFieldPacketRequestsCm
import all NarrowFieldPacketRequestsCm

public section

/-! Price the actual source and two parity packet split, retaining both
the physical per-packet room and actual chronological field count. -/
noncomputable section
namespace NarrowPacketControlRateCm

open BitTape BitXCode BitYBackend BitTape.Packing Filter
open TreeIO (width)
open NarrowFieldPacketRequestsCm (Job Kind requests rowFee price packet_source packet_bulk)
open BitTape.Private.Source (width_left width_right)
open private wrapped sourceCode bulkCode bulkFee from NarrowFieldPacketRequestsCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6300000

@[expose] def area (U : ℕ) := 4*U+8

def rowBound (U : ℕ) :=
  16*area U+TreeIO.cubic sourceCode (80*area U+180)+TreeIO.cubic bulkCode (80*area U+180)+
    TreeIO.cubic (NarrowBulkParityTemplateCm.program false) (80*area U+180)+
    TreeIO.cubic (NarrowBulkParityTemplateCm.program true) (80*area U+180)+50

def bound (U count : ℕ) := count*(rowBound U+2)+3*(count*(U+1))+7

theorem row (j : Job) (U : ℕ) (packet : width j.packet ≤ U) (even : width (j.bulk false) ≤ U)
    (odd : width (j.bulk true) ≤ U) : rowFee j ≤ rowBound U := by
  let V := area U
  have source : width j.source ≤ U := by rw [←packet_source]; exact (width_left j.packet).trans packet
  have saved : width (wrapped j) ≤ U+2 := by
    unfold wrapped
    rw [TreeIO.pair_width,TreeIO.nil_width]
    omega
  have full : width j.bulkInput ≤ 2*U+1 := by
    rw [←packet_bulk,TreeIO.pair_width]
    have one := ((width_right j.packet.right).trans (width_right j.packet)).trans packet
    have two := (((width_right j.packet.right.left).trans (width_left j.packet.right)).trans
      (width_right j.packet)).trans packet
    omega
  have startSource : TreeIO.bill sourceCode (wrapped j) j.source true 8 ≤ TreeIO.cubic sourceCode (80*V+180) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits V area
    omega
  have startBulk : TreeIO.bill bulkCode (wrapped j) j.bulkInput true 15 ≤ TreeIO.cubic bulkCode (80*V+180) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits V area
    omega
  have parity (flag : Bool) (fit : width (j.bulk flag) ≤ U) :
      bulkFee j flag ≤ TreeIO.cubic (NarrowBulkParityTemplateCm.program flag) (80*V+180) := by
    unfold bulkFee
    apply TreeIO.cubic_bound
    unfold TreeIO.visits V area
    omega
  have e := parity false even
  have o := parity true odd
  unfold rowFee rowBound
  change _ ≤ 16*V+TreeIO.cubic sourceCode (80*V+180)+TreeIO.cubic bulkCode (80*V+180)+
    TreeIO.cubic (NarrowBulkParityTemplateCm.program false) (80*V+180)+
    TreeIO.cubic (NarrowBulkParityTemplateCm.program true) (80*V+180)+50
  unfold V area at *
  omega

theorem paid (js : List Job) (U : ℕ) (fits : ∀ j∈js,width j.packet ≤ U ∧ ∀ k,width (j.request k) ≤ U) :
    price js ≤ bound U js.length := by
  have each : ∀ j∈js,rowFee j+2 ≤ rowBound U+2 := by
    intro j present
    have localFit := fits j present
    exact Nat.add_le_add_right (row j U localFit.1 (localFit.2 .evenBulk) (localFit.2 .oddBulk)) 2
  have copied (k : Kind) : (requests k js).length ≤ js.length*(U+1) :=
    BitTape.Packing.batch_length _ js (fun j h=>(fits j h).2 k)
  have sum : (js.map fun j=>rowFee j+2).sum ≤ js.length*(rowBound U+2) := by
    clear copied
    induction js with
    | nil => simp
    | cons j rest ih =>
      have head := each j List.mem_cons_self
      have tail := ih (fun j h=>fits j (List.mem_cons_of_mem _ h)) (fun j h=>each j (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add head tail).trans_eq (Nat.add_comm _ _)
  have source := copied .source
  have even := copied .evenBulk
  have odd := copied .oddBulk
  unfold NarrowFieldPacketRequestsCm.price bound
  omega

theorem tariff_rate {X : ℕ→Type} {U : Cost X} (u : Rate 0 U) :
    Rate 0 (fun N x=>rowBound (U N x)) := by
  let c := Rate.c (X:=X)
  have areaRate : Rate 0 (fun N x=>area (U N x)) := ((c 4).left u).add (c 8)
  have gas := ((c 80).left areaRate).add (c 180)
  have eval (code : T) : Rate 0 (fun N x=>TreeIO.cubic code (80*area (U N x)+180)) := by
    simpa only [zero_add] using TreeIO.cubic_rate code gas
  exact ((((((c 16).left areaRate).add (eval sourceCode)).add (eval bulkCode)).add
    (eval (NarrowBulkParityTemplateCm.program false))).add (eval (NarrowBulkParityTemplateCm.program true))).add (c 50)

theorem rate {X : ℕ→Type} {a : ℝ} {U count : Cost X} (u : Rate 0 U) (n : Rate a count) :
    Rate a (fun N x=>bound (U N x) (count N x)) :=
  ((n.right ((tariff_rate u).add (Rate.c 2))).add ((Rate.c 3).left (n.right (u.add (Rate.c 1))))).add
    ((Rate.c 7).widen n.sign)

end NarrowPacketControlRateCm

#print axioms NarrowPacketControlRateCm.paid
#print axioms NarrowPacketControlRateCm.rate
