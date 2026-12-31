/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideMainDemandCm
public import Batteries.Tactic.OpenPrivate
import all WideMainDemandCm

public section

/-! Re-read the original Main receipts without deduplication. The
completion mask sees all narrow-first and high wide requirements,
with one record for each original private ordinal. -/
noncomputable section
namespace MainStockErasureRequestsCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open BandLowerDependenciesCm (bounds)
open WideMainDemandCm (Base Port bank info demand)
open private source scratch copy flipLink flip surveyLink survey from WideMainDemandCm

local instance : DecidableEq Port := Classical.decEq _

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def block := (copy.seq (flipLink.subcall PrivateRowChronologyCm.flush)).seq survey
@[expose] def requestPort : Port := .inr (.inl (.inl .out))

@[expose] def fee {N : ℕ} (firstLo firstHi M : ℕ) (rs : List (Record N)) :=
  let raw := (batch (mainFrame firstLo firstHi) rs).length
  (3*raw+4+1+(raw+1))+1+HistoryDemandSurveyCm.mainPrice M rs.length

theorem exec {N : ℕ} (main : Store Base Cell) (lower firstLo firstHi M : ℕ) (rs : List (Record N))
    (archived : main CappedPrivateDescendantBatchCm.descendantPort =
      (batch (mainFrame firstLo firstHi) rs).reverse)
    (ctx : width (bounds lower (FifthOwnRationalPopulation.rationalCutoff N))≤M)
    (count : rs.length.size≤M)
    (fits : ∀ r∈rs, width (mainFrame firstLo firstHi r)≤M ∧
      Survey.wr (mainKeys lower (FifthOwnRationalPopulation.rationalCutoff N) r)≤M ∧
      mainFee lower (FifthOwnRationalPopulation.rationalCutoff N) r≤M) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    block.Exec (bank main (WideDemandDictionaryCm.bank (tape (Survey.state (bounds lower hi) 0 0)) [] [] []) [])
      (bank main (WideDemandDictionaryCm.bank (tape (info lower hi rs).h) [] []
        (Survey.records (demand lower hi rs) 0)) []) (fee firstLo firstHi M rs) := by
  intro hi
  let raw := batch (mainFrame firstLo firstHi) rs
  let head := tape (Survey.state (bounds lower hi) 0 0)
  let stage (data req extra : List Cell) := bank main (WideDemandDictionaryCm.bank data [] [] req) extra
  have a := Block.copy_exec source scratch (by nofun) (m:=stage head [] []) (s:=stage head [] raw.reverse)
    archived rfl rfl (by rintro (_|(_|u)) h; rfl; rfl; cases u; exact (h rfl).elim)
  have b := flipLink.subrun (PrivateRowChronologyCm.flush_exec raw [])
    (m:=stage head [] raw.reverse) (s:=stage head raw [])
    (by intro i; cases i <;> rfl) (by intro i; cases i; rfl; exact List.append_nil _)
    (by
      rintro (_|((p|_)|u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · rfl
      · cases u
        cases h)
  have observed := HistoryDemandSurveyCm.main_run lower hi firstLo firstHi 0 0 M rs ctx
    (by simpa only [Nat.zero_add] using count) (Nat.zero_le _) fits
  simp only [Nat.zero_add, Nat.zero_max] at observed
  have c := surveyLink.subrun observed (m:=stage head raw [])
    (s:=stage (tape (info lower hi rs).h) (Survey.records (demand lower hi rs) 0) [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|((_|_)|u)) h; rfl; cases h; rfl; cases u; rfl)
  simpa only [block, copy, flipLink, survey, fee, raw, List.length_reverse] using (a.seq b).seq c

end MainStockErasureRequestsCm

#print axioms MainStockErasureRequestsCm.exec
