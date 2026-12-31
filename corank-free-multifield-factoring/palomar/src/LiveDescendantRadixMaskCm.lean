/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DescendantInstalledRadixMaskCm
public import PrivateSeededPairedBandsCm
import all PrivateRadixCompletionCm
import all CorrectedRuntimeBandQueueCm
import all CappedPrivateFirstBandCm

public section

/-! Copy the actual first-band requests and paired success certificates
from their live ports. Leave the original private row tape untouched. -/
noncomputable section
namespace LiveDescendantRadixMaskCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record requests)
open PairedBandTargetQueueCm (Tag frames)
open DescendantInstalledRadixMaskCm (input output mask fee)
open PrivateCompletionDictionaryCm (records)

set_option maxRecDepth 32000
set_option maxHeartbeats 4700000

abbrev Live := PrivateSeededPairedBandsCm.Port
abbrev Port := Live ⊕ (DescendantInstalledRadixMaskCm.Tape ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (band : Store Live Cell) (radix : Store DescendantInstalledRadixMaskCm.Tape Cell)
    (work : List Cell) : Store Port Cell := Sum.elim band (Sum.elim radix fun _ => work)

@[expose] def requestPort : Live := .inl (.inl CappedPrivateFirstBandCm.requestTape)
@[expose] def certificatePort : Live := PrivateSeededPairedBandsCm.firstKeyPort
@[expose] def maskPort : Port := .inr (.inl DescendantInstalledRadixMaskCm.maskSlot)

private def queryWire : Port := .inr (.inl (.inl (.inl (.inl (.inr (.inl .src))))))
private def tableWire : Port := .inr (.inl (.inr (.inl .src)))
private def scratch : Port := .inr (.inr ())

private def kernelLink : Link DescendantInstalledRadixMaskCm.Tape Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def flipLink : Link Bool Port where
  toSlot | false => some scratch | true => some tableWire
  fromSlot | .inr (.inr ()) => some false | .inr (.inl (.inr (.inl .src))) => some true | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|((_|(p|_))|u)) i h
    · cases h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases u
      cases h
      rfl

private def copyRequest := Block.copy (.inl requestPort : Port) queryWire (by nofun)
private def copyCertificate := Block.copy (.inl certificatePort : Port) scratch (by nofun)
private def flipCertificate := flipLink.subcall PrivateRowChronologyCm.flush
private def run := kernelLink.subcall DescendantInstalledRadixMaskCm.block

def block := ((copyRequest.seq copyCertificate).seq flipCertificate).seq run

@[expose] def setupFee (certs : List PrivateCompletionMaskCm.Certificate) (req : List (List ℕ)) :=
  (3*(Survey.records req 0).length+4 + 1 + (3*(PrivateCompletionDictionaryCm.frames certs).length+4)) + 1 +
    ((PrivateCompletionDictionaryCm.frames certs).length+1)

@[expose] def blank : Store PrivateRadixQueriesCm.Cap Cell := fun _ => []

theorem mounted (band : Store Live Cell) (req : List (List ℕ)) (tags : List Tag) (w M : ℕ)
    (liveRequests : band requestPort = Survey.records req 0)
    (liveCertificates : band certificatePort = (frames tags).reverse)
    (rowWidth : Survey.largest req ≤ w) (numericWidth : w ≤ M)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys req 0, k < 2^w)
    (ticketFit : (PrivateRadixQueriesCm.keys req 0).length ≤ 2^w)
    (certFit : ∀ c ∈ records tags,
      PrivateRadixQueriesCm.primeKey c.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ M) :
    let certs := records tags
    ∃ last, block.Exec (bank band (input blank w [] []) [])
      (bank band (output blank w last certs req) []) (setupFee certs req+1+fee w M certs req) ∧
      bank band (output blank w last certs req) [] maskPort = mask certs req := by
  intro certs
  let rb := Survey.records req 0
  let cb := PrivateCompletionDictionaryCm.frames certs
  let st := bank band (input blank w [] []) []
  let requested := bank band (input blank w [] req) []
  let copied := bank band (input blank w [] req) cb.reverse
  let ready := bank band (input blank w certs req) []
  have a := Block.copy_exec (.inl requestPort : Port) queryWire (by nofun)
    (m:=st) (s:=requested) liveRequests rfl rfl (by
      rintro (_|(((((q|(p|u))|e)|(lk|rg))|(t|x))|z)) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases u; rfl
      · rcases e with (k|v)
        · cases k <;> rfl
        · cases v
          rfl
      · rfl
      · rfl
      · rfl
      · cases x <;> rfl
      · cases z
        rfl)
  have b := Block.copy_exec (.inl certificatePort : Port) scratch (by nofun)
    (m:=requested) (s:=copied) (a:=cb.reverse) liveCertificates rfl rfl (by
      rintro (_|(_|u)) h
      · rfl
      · rfl
      · cases u
        exact (h rfl).elim)
  have sorted := flipLink.subrun (PrivateRowChronologyCm.flush_exec cb [])
    (m:=copied) (s:=ready)
    (by intro p; cases p <;> rfl)
    (by intro p; cases p; rfl; exact List.append_nil _)
    (by
      rintro (_|((_|(p|q))|u)) h
      · rfl
      · rfl
      · cases p <;> first | rfl | cases h
      · cases q <;> rfl
      · cases u
        cases h)
  obtain ⟨last, measured, exactMask⟩ := DescendantInstalledRadixMaskCm.exec blank req tags w M rowWidth
    numericWidth keyFit ticketFit certFit
  have computed := kernelLink.subrun measured (m:=ready) (s:=bank band (output blank w last certs req) [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  refine ⟨last, ?_, exactMask⟩
  simpa only [block, copyRequest, copyCertificate, flipCertificate, run, setupFee, cb, rb, List.length_reverse] using
    ((a.seq b).seq sorted).seq computed

theorem actual_request_tape {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (runtime : Store CorrectedRuntimeBandQueueCm.Port Cell) (lo hi : ℕ) (rs : List (Record N))
    (first later fail : List Cell) :
    PrivateSeededPairedBandsCm.bank (PrivateSeededRuntimeBandCm.bank (CappedPrivateFirstBandCm.output seed lo hi rs)
      runtime) [] first later fail requestPort = Survey.records (requests lo hi rs) 0 := by rfl

theorem ordinal_mask {N : ℕ} (rs : List (Record N)) (lo hi i : ℕ)
    (certs : List PrivateCompletionMaskCm.Certificate) (r : Record N)
    (numbered : rs.map Prod.fst = List.range' 0 rs.length)
    (hit : rs[i]? = some r) :
    r.1 = i ∧ (mask certs (requests lo hi rs))[i]? =
      some (.bit ((PrivateDescendantTagsCm.keys lo hi r.2).all (PrivateCompletionMaskCm.covered certs))) := by
  have bound : i<rs.length := List.getElem?_eq_some_iff.mp hit |>.1
  have position := congrArg (fun xs : List ℕ => xs[i]?) numbered
  rw [List.getElem?_map, hit, List.getElem?_range' bound] at position
  refine ⟨?_,?_⟩
  · simpa using Option.some.inj position
  · simp only [mask, bits, requests, List.getElem?_map, hit, Option.map_some]

end LiveDescendantRadixMaskCm

#print axioms LiveDescendantRadixMaskCm.mounted
#print axioms LiveDescendantRadixMaskCm.ordinal_mask
