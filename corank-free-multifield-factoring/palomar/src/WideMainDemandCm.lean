/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDemandDictionaryCm
public import HistoryDemandClosureCm
public import Batteries.Tactic.OpenPrivate
import all HistoryDemandClosureCm

public section

/-! Refilter the sealed Main word archive above the narrow schedule's
top. The resulting queue contains the exact distinct wide targets. -/
noncomputable section
namespace WideMainDemandCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open BandLowerDependenciesCm (bounds)
open BandDemandTargetMountCm (keys)
open private main_keys from HistoryDemandClosureCm

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000

abbrev Base := CappedPrivateFirstBandCm.Base
abbrev Port := Base ⊕ (WideDemandDictionaryCm.Port ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (main : Store Base Cell) (q : Store WideDemandDictionaryCm.Port Cell) (extra : List Cell) : Store Port Cell :=
  Sum.elim main (Sum.elim q (fun _ => extra))

@[expose] def queuePort : Port := .inr (.inl (.inr .out))
@[expose] def widthPort : Port := .inr (.inl (.inr .x))
private def source : Port := .inl CappedPrivateDescendantBatchCm.descendantPort
private def rawPort : Port := .inr (.inl (.inl .out))
private def scratch : Port := .inr (.inr ())

private def copy := Block.copy source scratch (by nofun)

private def flipLink : Link Bool Port where
  toSlot | false => some scratch | true => some rawPort
  fromSlot | .inr (.inr ()) => some false | .inr (.inl (.inl .out)) => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|((p|_)|u)) i h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases u; cases h; rfl

private def surveyLink : Link Once.Port Port where
  toSlot p := some (.inr (.inl (.inl p)))
  fromSlot | .inr (.inl (.inl p)) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|((_|_)|_)) i h <;> cases h; rfl

private def dictionaryLink : Link WideDemandDictionaryCm.Port Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def flip := flipLink.subcall PrivateRowChronologyCm.flush
private def survey := surveyLink.subcall HistoryDemandSurveyCm.mainSurvey
private def dictionary := dictionaryLink.subcall WideDemandDictionaryCm.block
def block := ((copy.seq flip).seq survey).seq dictionary

@[expose] def demand {N : ℕ} (lo hi : ℕ) (rs : List (Record N)) := rs.map (mainKeys lo hi)
@[expose] def primes {N : ℕ} (lo hi : ℕ) (rs : List (Record N)) := keys (demand lo hi rs)

@[expose] def info {N : ℕ} (lo hi : ℕ) (rs : List (Record N)) : Survey.Before.Info :=
  ⟨rs.length, Survey.largest (demand lo hi rs), bounds lo hi⟩

@[expose] def fee {N : ℕ} (lo hi firstLo firstHi M : ℕ) (rs : List (Record N)) :=
  let n := (batch (mainFrame firstLo firstHi) rs).length
  (3*n+4+1+(n+1))+1+HistoryDemandSurveyCm.mainPrice M rs.length+1+
    WideDemandDictionaryCm.fee (info lo hi rs) (demand lo hi rs)

theorem run {N : ℕ} (main : Store Base Cell) (lo hi firstLo firstHi M : ℕ) (rs : List (Record N))
    (archived : main CappedPrivateDescendantBatchCm.descendantPort = (batch (mainFrame firstLo firstHi) rs).reverse)
    (ctx : width (bounds lo hi) ≤ M) (count : rs.length.size ≤ M)
    (fits : ∀ r ∈ rs, width (mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (mainKeys lo hi r) ≤ M ∧ mainFee lo hi r ≤ M) :
    let hdr := info lo hi rs
    block.Exec (bank main (WideDemandDictionaryCm.bank (tape (Survey.state (bounds lo hi) 0 0)) [] [] []) [])
      (bank main (WideDemandDictionaryCm.bank (tape hdr.h) (tape (num hdr.u))
        (RelaxedTerminalQueueCm.records hdr.u (primes lo hi rs)) []) [])
      (fee lo hi firstLo firstHi M rs) := by
  intro hdr
  let raw := batch (mainFrame firstLo firstHi) rs
  let head := tape (Survey.state (bounds lo hi) 0 0)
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
  have observed := HistoryDemandSurveyCm.main_run lo hi firstLo firstHi 0 0 M rs ctx
    (by simpa only [Nat.zero_add] using count) (Nat.zero_le _) fits
  simp only [Nat.zero_add, Nat.zero_max] at observed
  have c := surveyLink.subrun observed (m:=stage head raw []) (s:=stage (tape hdr.h) (Survey.records (demand lo hi rs) 0) [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|((_|_)|u)) h; rfl; cases h; rfl; cases u; rfl)
  have d := dictionaryLink.subrun (WideDemandDictionaryCm.exec hdr (demand lo hi rs)
    (by simp [hdr,info,demand]) rfl)
    (m:=stage (tape hdr.h) (Survey.records (demand lo hi rs) 0) [])
    (s:=bank main (WideDemandDictionaryCm.bank (tape hdr.h) (tape (num hdr.u))
      (RelaxedTerminalQueueCm.records hdr.u (primes lo hi rs)) []) [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  simpa only [block, copy, flip, survey, dictionary, fee, raw, List.length_reverse] using ((a.seq b).seq c).seq d

theorem pending {N : ℕ} (main : List (Record N)) {lo hi p : ℕ}
    (seen : HistoryDemandClosureCm.MainOffered main p) (after : lo<p) (before : p≤hi) :
    p ∈ primes lo hi main :=
  (BandDemandTargetMountCm.key_mem _ _).mpr (main_keys main seen after before)

theorem stock_inputs {N : ℕ} (main : List (Record N)) {upper p : ℕ}
    (seen : HistoryDemandClosureCm.MainOffered main p)
    (above : upper<p) (below : p≤FifthOwnRationalPopulation.rationalCutoff N) :
    p ∈ primes upper (FifthOwnRationalPopulation.rationalCutoff N) main :=
  pending main seen above below

end WideMainDemandCm

#print axioms WideMainDemandCm.run
#print axioms WideMainDemandCm.stock_inputs
