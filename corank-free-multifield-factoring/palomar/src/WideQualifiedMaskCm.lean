/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainStockErasureRequestsCm
public import WideCompletionGateCm
public import SuccessfulDescendantBitsCm
public import Batteries.Tactic.OpenPrivate
public import LiveDescendantRadixMaskCm
import all LiveDescendantRadixMaskCm
import all SuccessfulDescendantMaskCm
import all PrivateRadixCompletionCm

public section

/-! Use the actual gated mixed certificates and stock-range numbered
Main demands in the same successful-outcome mask and binary count. -/
noncomputable section
namespace WideQualifiedMaskCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame)
open SuccessfulDescendantMaskCm (start result)
open private queryWire tableWire from LiveDescendantRadixMaskCm

set_option maxRecDepth 35000
set_option maxHeartbeats 5300000

abbrev Mask := SuccessfulDescendantMaskCm.Port
abbrev Demand := WideMainDemandCm.Port
abbrev Gate := WideCompletionGateCm.Port
abbrev Port := Mask ⊕ (Demand ⊕ (Gate ⊕ Unit))

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (mask : Store Mask Cell) (demands : Store Demand Cell) (gate : Store Gate Cell)
    (scratch : List Cell) : Store Port Cell :=
  Sum.elim mask (Sum.elim demands (Sum.elim gate (fun _=>scratch)))

@[expose] def maskPort : Port := .inl SuccessfulDescendantMaskCm.cleanMask
@[expose] def countPort : Port := .inl SuccessfulDescendantMaskCm.cleanCount
private def querySlot : Port := .inl (.inl queryWire)
private def certSlot : Port := .inl (.inl tableWire)
private def scratchSlot : Port := .inr (.inr (.inr ()))
private def recordSource : Port := .inr (.inl MainStockErasureRequestsCm.requestPort)
private def certificateSource : Port := .inr (.inr (.inl .result))

private def radixLink : Link DescendantInstalledRadixMaskCm.Tape Port where
  toSlot i := some (.inl (.inl (.inr (.inl i))))
  fromSlot | .inl (.inl (.inr (.inl i))) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (((_|(_|_))|_)|_) i h <;> cases h; rfl

private def maskLink : Link Mask Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def flipLink : Link Bool Port where
  toSlot | false => some scratchSlot | true => some certSlot
  fromSlot
    | .inr (.inr (.inr ())) => some false
    | .inl (.inl (.inr (.inl (.inr (.inl .src))))) => some true
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (m|(_|(_|u))) i h
    · rcases m with (live|_)
      · rcases live with (_|((_|(p|_))|_))
        · cases h
        · cases h
        · cases p <;> cases h; rfl
        · cases h
        · cases h
      · cases h
    · cases h
    · cases h
    · cases u; cases h; rfl

private def copyQueries := Block.copy recordSource querySlot (by nofun)
private def copyCerts := Block.copy certificateSource scratchSlot (by nofun)
private def flip := flipLink.subcall PrivateRowChronologyCm.flush
private def radix := radixLink.subcall DescendantInstalledRadixMaskCm.block
private def qualify := maskLink.subcall SuccessfulDescendantMaskCm.qualify

def block := (((copyQueries.seq copyCerts).seq flip).seq radix).seq qualify

@[expose] def getLiveBase (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (kernel : Store DescendantInstalledRadixMaskCm.Tape Cell) : Store LiveDescendantRadixMaskCm.Port Cell :=
  LiveDescendantRadixMaskCm.bank band kernel []

@[expose] def startRadix (band : Store LiveDescendantRadixMaskCm.Live Cell) (w : ℕ)
    (certs : List PrivateCompletionMaskCm.Certificate) (reqs : List (List ℕ)) : Store Mask Cell :=
  start (getLiveBase band (DescendantInstalledRadixMaskCm.input LiveDescendantRadixMaskCm.blank w certs reqs))

@[expose] def setupFee (reqs : List (List ℕ)) (certs : List PrivateCompletionMaskCm.Certificate) :=
  (3*(Survey.records reqs 0).length+4+1+(3*(PrivateCompletionDictionaryCm.frames certs).length+4)) + 1 +
    ((PrivateCompletionDictionaryCm.frames certs).length+1)

theorem mounted {N : ℕ} {valid : ℕ→T→Prop} (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (demand : Store Demand Cell) (gate : Store Gate Cell) (main : List (Record N))
    (tags : List (PrivateCompletionDictionaryCm.ReachedTag valid)) (lower firstLo firstHi w M : ℕ)
    (readMain : band (.inl (.inl CappedPrivateFirstBandCm.ledger)) =
      (batch (mainFrame firstLo firstHi) main).reverse)
    (readQueries : demand MainStockErasureRequestsCm.requestPort =
      Survey.records (CappedPrivateDescendantDemandCm.requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0)
    (readCerts : gate .result = (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records tags)).reverse)
    (time : 30≤M) (fitRows : ∀ r∈main, width (mainFrame firstLo firstHi r)≤M)
    (rowWidth : Survey.largest (CappedPrivateDescendantDemandCm.requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) ≤ w)
    (numericWidth : w≤M)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys
      (CappedPrivateDescendantDemandCm.requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0, k<2^w)
    (ticketFit : (PrivateRadixQueriesCm.keys
      (CappedPrivateDescendantDemandCm.requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0).length≤2^w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records tags,
      PrivateRadixQueriesCm.primeKey c.1<2^w ∧ width (PrivateCompletionDictionaryCm.record c)≤M) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    let certs := PrivateCompletionDictionaryCm.records tags
    let reqs := CappedPrivateDescendantDemandCm.requests lower hi main
    let clean := SuccessfulDescendantMaskCm.mask main certs lower hi
    ∃ last,
      let out := bank (result
        (getLiveBase band (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs reqs))
        clean) demand gate []
      block.Exec (bank (startRadix band w [] []) demand gate []) out
        (setupFee reqs certs+1+DescendantInstalledRadixMaskCm.fee w M certs reqs+1+
          SuccessfulDescendantMaskCm.qualifyFee (batch (mainFrame firstLo firstHi) main)
            (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs reqs) M) ∧
      out maskPort = bits clean ∧ out countPort = Compact.bin (clean.count true) := by
  intro hi certs reqs clean
  let raw := PrivateCompletionDictionaryCm.frames certs
  let stage req cs tmp := bank (startRadix band w cs req) demand gate tmp
  have a := Block.copy_exec recordSource querySlot (by nofun) (m:=stage [] [] []) (s:=stage reqs [] [])
    (a:=Survey.records reqs 0) readQueries rfl rfl (by
      rintro (m|(_|(_|u))) h
      · rcases m with (live|(_|(_|(_|u))))
        · rcases live with (_|((q|(t|x))|z))
          · rfl
          · rcases q with (((_|(p|v))|e)|(_|_))
            · rfl
            · cases p <;> first | rfl | exact (h rfl).elim
            · cases v; rfl
            · rcases e with (k|v)
              · cases k <;> rfl
              · cases v; rfl
            · rfl
            · rfl
          · rfl
          · cases x <;> rfl
          · cases z; rfl
        · rfl
        · rfl
        · rfl
        · cases u; rfl
      · rfl
      · rfl
      · cases u; rfl)
  have b := Block.copy_exec certificateSource scratchSlot (by nofun)
    (m:=stage reqs [] []) (s:=stage reqs [] raw.reverse) (a:=raw.reverse) readCerts rfl rfl (by
      rintro (_|(_|(_|u))) h
      · rfl
      · rfl
      · rfl
      · cases u; exact (h rfl).elim)
  have c := flipLink.subrun (PrivateRowChronologyCm.flush_exec raw [])
    (m:=stage reqs [] raw.reverse) (s:=stage reqs certs [])
    (by intro p; cases p <;> rfl)
    (by intro p; cases p; rfl; exact List.append_nil _)
    (by
      rintro (m|(_|(_|u))) h
      · rcases m with (live|(_|(_|(_|v))))
        · rcases live with (_|((_|(p|q))|z))
          · rfl
          · rfl
          · cases p <;> first | rfl | cases h
          · cases q <;> rfl
          · cases z; rfl
        · rfl
        · rfl
        · rfl
        · cases v; rfl
      · rfl
      · rfl
      · cases u; cases h)
  obtain ⟨last, completed, exactMask⟩ := DescendantInstalledRadixMaskCm.exec LiveDescendantRadixMaskCm.blank
    reqs tags w M rowWidth numericWidth keyFit ticketFit certFit
  let live := getLiveBase band (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs reqs)
  have d := radixLink.subrun completed (m:=stage reqs certs []) (s:=bank (start live) demand gate [])
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (m|(_|(_|u))) h
      · rcases m with (live|(_|(_|(_|v))))
        · rcases live with (_|(_|u))
          · rfl
          · cases h
          · cases u; rfl
        · rfl
        · rfl
        · rfl
        · cases v; rfl
      · rfl
      · rfl
      · cases u; rfl)
  have checked : live LiveDescendantRadixMaskCm.maskPort = bits (DescendantMaskCountCm.decisions certs reqs) := exactMask
  have n : (DescendantMaskCountCm.decisions certs reqs).length=main.length := by
    simp [reqs, DescendantMaskCountCm.decisions, CappedPrivateDescendantDemandCm.requests]
  have accept := SuccessfulDescendantBitsCm.qualified live main firstLo firstHi M
    (DescendantMaskCountCm.decisions certs reqs) n time fitRows readMain checked
  refine ⟨last, ?_, rfl, rfl⟩
  simpa only [block, copyQueries, copyCerts, flip, radix, qualify, setupFee, raw, List.length_reverse] using
    (((a.seq b).seq c).seq d).seq
    (maskLink.subrun accept (m:=bank (start live) demand gate []) (s:=bank (result live clean) demand gate [])
      (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h))

end WideQualifiedMaskCm

#print axioms WideQualifiedMaskCm.mounted
