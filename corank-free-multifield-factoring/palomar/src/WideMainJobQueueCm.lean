/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideAuxJobQueueCm

public section

/-! The queue callback consumes the actual deduplicated wide demands.
The resident auxiliary field and next ordinal are carried on its
context tape. -/
noncomputable section
namespace WideMainJobQueueCm

open BitTape BitXCode BitTape.Packing
open BitTape.Packing.Queue (Reg place)
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open WideMainDemandCm (info primes)

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000

abbrev Demand := WideMainDemandCm.Port
abbrev Port := Demand ⊕ Reg

@[expose] def bank (q : Store Demand Cell) (loop : Store Reg Cell) : Store Port Cell := Sum.elim q loop

@[expose] def replyPort : Port := .inr .rev

private def demandLink : Link Demand Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def loopLink : Link Reg Port where
  toSlot | .src => some (.inl WideMainDemandCm.queuePort) | p => some (.inr p)
  fromSlot
    | .inl (.inr (.inl (.inr .out))) => some .src
    | .inr .src => none
    | .inr p => some p
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_|((_|p)|_))|g) i h
    · cases h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases g <;> cases h <;> rfl

def block (P : Draw.Block Pair.Port) :=
  (demandLink.subcall WideMainDemandCm.block).draw.seq (loopLink.drawSub (WideAuxJobQueueCm.block P))

theorem reached {N : ℕ} (P : Draw.Block Pair.Port) (main : Store WideMainDemandCm.Base Cell)
    (lo hi firstLo firstHi M ordinal : ℕ) (rs : List (Record N)) (field : T) (log : List Cell)
    (archive : main CappedPrivateDescendantBatchCm.descendantPort = (batch (mainFrame firstLo firstHi) rs).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi) ≤ M) (count : rs.length.size ≤ M)
    (fits : ∀ r ∈ rs, width (mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (mainKeys lo hi r) ≤ M ∧ mainFee lo hi r ≤ M)
    {reply fair coins work}
    (trace : WideAuxJobQueueCm.Trace P (info lo hi rs).u field ordinal (primes lo hi rs) reply fair coins work) :
    let hdr := info lo hi rs
    let before := WideMainDemandCm.bank main
      (WideDemandDictionaryCm.bank (tape (Survey.state (BandLowerDependenciesCm.bounds lo hi) 0 0)) [] [] []) []
    let after := WideMainDemandCm.bank main (WideDemandDictionaryCm.bank (tape hdr.h) (tape (num hdr.u)) [] []) []
    Draw.Covers fair 0 coins ∧
      (block P).Exec (bank before (place (WideAuxJobInputCm.context ordinal field) [] log))
        (bank after (place (WideAuxJobInputCm.context (ordinal+(primes lo hi rs).length) field) []
          ((batch id reply).reverse++log))) coins
        (WideMainDemandCm.fee lo hi firstLo firstHi M rs+1+(work+1)) := by
  intro hdr before after
  let q := RelaxedTerminalQueueCm.records hdr.u (primes lo hi rs)
  let opened := WideMainDemandCm.bank main (WideDemandDictionaryCm.bank (tape hdr.h) (tape (num hdr.u)) q []) []
  let initial := place (WideAuxJobInputCm.context ordinal field) [] log
  let completed := place (WideAuxJobInputCm.context (ordinal+(primes lo hi rs).length) field) []
    ((batch id reply).reverse++log)
  have plan := demandLink.subrun (WideMainDemandCm.run main lo hi firstLo firstHi M rs archive ctx count fits)
    (m:=bank before initial) (s:=bank opened initial)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  obtain ⟨fair, executed⟩ := WideAuxJobQueueCm.reached trace log
  have ran := loopLink.drawRun executed (m:=bank opened initial) (s:=bank after completed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_|((p|q)|u))|r) h
      · rfl
      · cases p <;> rfl
      · cases q <;> first | rfl | cases h
      · cases u; rfl
      · cases r <;> first | rfl | cases h)
  exact ⟨fair, by simpa only [block, List.nil_append] using plan.draw.seq ran⟩

end WideMainJobQueueCm

#print axioms WideMainJobQueueCm.reached
