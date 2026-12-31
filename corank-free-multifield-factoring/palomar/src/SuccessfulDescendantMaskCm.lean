/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DescendantMaskCountCm
public import MainOutcomeBitsCm
public import PrivateMaskConjunctionCm

public section

/-! Before measuring the retained prefix, combine the live radix mask
with the successful Main outcomes at the same original ordinals. -/
noncomputable section
namespace SuccessfulDescendantMaskCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record requests)
open HistoryDemandSurveyCm (mainFrame)
open TreeIO (width)
open PairedBandTargetQueueCm (Tag frames)
open DescendantMaskCountCm (decisions)
open MainOutcomeBitsCm (successful flags)

set_option maxRecDepth 33000
set_option maxHeartbeats 4500000

abbrev Live := LiveDescendantRadixMaskCm.Port
abbrev Gate := PrivateMaskConjunctionCm.Port
abbrev Count := DescendantMaskCountCm.CountPort
abbrev Port := Live ⊕ (Walk.Port ⊕ (Gate ⊕ (Count ⊕ Unit)))

local instance : DecidableEq Port := Classical.decEq _

@[expose] def receiptPort : Live := .inl (.inl (.inl CappedPrivateFirstBandCm.ledger))
@[expose] def cleanMask : Port := .inr (.inr (.inl .success))
def cleanCount : Port := .inr (.inr (.inr (.inl .count)))
private def scratch : Port := .inr (.inr (.inr (.inr ())))
private def receiptWire : Port := .inr (.inl .src)
private def rawMask : Port := .inr (.inr (.inl .keys))
private def countSrc : Port := .inr (.inr (.inr (.inl .src)))

def bank (live : Store Live Cell) (walk : Store Walk.Port Cell) (gate : Store Gate Cell)
    (count : Store Count Cell) (spare : List Cell) : Store Port Cell
  | .inl i => live i
  | .inr (.inl i) => walk i
  | .inr (.inr (.inl i)) => gate i
  | .inr (.inr (.inr (.inl i))) => count i
  | .inr (.inr (.inr (.inr ()))) => spare

private def flipLink : Link Bool Port where
  toSlot | false => some scratch | true => some receiptWire
  fromSlot | .inr (.inr (.inr (.inr ()))) => some false | .inr (.inl .src) => some true | _ => none
  forward := by intro b p h; cases b <;> cases h <;> rfl
  backward := by
    rintro (_|(p|(_|(_|u)))) b h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases h
    · cases u
      cases h
      rfl

private def walkLink : Link Walk.Port Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro p q h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def gateLink : Link Gate Port where
  toSlot p := some (.inr (.inr (.inl p)))
  fromSlot | .inr (.inr (.inl p)) => some p | _ => none
  forward := by intro p q h; cases h; rfl
  backward := by rintro (_|(_|(_|_))) i h <;> cases h; rfl

private def countLink : Link Count Port where
  toSlot p := some (.inr (.inr (.inr (.inl p))))
  fromSlot | .inr (.inr (.inr (.inl p))) => some p | _ => none
  forward := by intro p q h; cases h; rfl
  backward := by rintro (_|(_|(_|(_|_)))) i h <;> cases h; rfl

private def liveLink : Link Live Port where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro p q h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def readReceipts := Block.copy (.inl receiptPort : Port) scratch (by nofun)
private def orient := flipLink.subcall PrivateRowChronologyCm.flush
private def extract := walkLink.subcall MainOutcomeBitsCm.block
private def saveSuccess := Block.move receiptWire cleanMask (by nofun)
private def readKeyMask := Block.copy (.inl LiveDescendantRadixMaskCm.maskPort : Port) rawMask (by nofun)
private def both := gateLink.subcall PrivateMaskConjunctionCm.block
private def readClean := Block.copy cleanMask countSrc (by nofun)
private def count := countLink.subcall DescendantMaskCountCm.counter

def qualify := ((((((readReceipts.seq orient).seq extract).seq saveSuccess).seq readKeyMask).seq both).seq readClean).seq count
def block := (liveLink.subcall LiveDescendantRadixMaskCm.block).seq qualify

@[expose] def mask {N : ℕ} (rs : List (Record N)) (certs : List PrivateCompletionMaskCm.Certificate) (lo hi : ℕ) :=
  List.zipWith (·&&·) (flags rs) (decisions certs (requests lo hi rs))

def start (live : Store Live Cell) :=
  bank live (Walk.place [] .nil []) (PrivateMaskConjunctionCm.bank [] [] [])
    (DescendantMaskCountCm.bank [] [] []) []

def result (live : Store Live Cell) (clean : List Bool) :=
  bank live (Walk.place [] .nil []) (PrivateMaskConjunctionCm.bank (bits clean) [] [])
    (DescendantMaskCountCm.bank [] (Compact.bin (clean.count true)) []) []

def qualifyFee (raw : List Cell) (success keys : List Bool) (M : ℕ) :=
  let clean := List.zipWith (·&&·) success keys
  ((((((3*raw.length+4+1+(raw.length+1))+1+Walk.price MainOutcomeBitsCm.program M success.length)+1+
     (4*success.length+7))+1+(3*keys.length+4))+1+(success.length+1+1+(clean.length+1)))+1+
     (3*clean.length+4))+1+
     (5*clean.length+Countdown.work (clean.count true) 0+1)

theorem qualified {N : ℕ} (live : Store Live Cell) (rs : List (Record N)) (lo hi M : ℕ)
    (certs : List PrivateCompletionMaskCm.Certificate) (time : 30≤M)
    (fits : ∀ r ∈ rs, width (mainFrame lo hi r) ≤ M)
    (receipts : live receiptPort = (batch (mainFrame lo hi) rs).reverse)
    (keyMask : live LiveDescendantRadixMaskCm.maskPort = bits (decisions certs (requests lo hi rs))) :
    qualify.Exec (start live) (result live (mask rs certs lo hi))
      (qualifyFee (batch (mainFrame lo hi) rs) (flags rs) (decisions certs (requests lo hi rs)) M) := by
  let raw := batch (mainFrame lo hi) rs
  let good := flags rs
  let keys := decisions certs (requests lo hi rs)
  let clean := mask rs certs lo hi
  let stage (src success keys ready spare : List Cell) :=
    bank live (Walk.place src .nil []) (PrivateMaskConjunctionCm.bank success keys [])
      (DescendantMaskCountCm.bank ready [] []) spare
  have copied := Block.copy_exec (.inl receiptPort : Port) scratch (by nofun)
    (m:=start live) (s:=stage [] [] [] [] raw.reverse) receipts rfl rfl (by
      rintro (_|(_|(_|(_|u)))) h
      · rfl
      · rfl
      · rfl
      · rfl
      · cases u; exact (h rfl).elim)
  have read := flipLink.subrun (PrivateRowChronologyCm.flush_exec raw [])
    (m:=stage [] [] [] [] raw.reverse) (s:=stage raw [] [] [] [])
    (by intro b; cases b <;> rfl) (by intro b; cases b; rfl; exact List.append_nil _)
    (by
      rintro (_|(p|(_|(_|u)))) h
      · rfl
      · cases p <;> first | rfl | cases h
      · rfl
      · rfl
      · cases u; cases h)
  have extracted := walkLink.subrun (MainOutcomeBitsCm.exec lo hi M rs time fits)
    (m:=stage raw [] [] [] []) (s:=stage (bits good) [] [] [] [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|(_|(_|u)))) h; rfl; cases h; rfl; rfl; cases u; rfl)
  have moved := Block.move_exec receiptWire cleanMask (by nofun)
    (m:=stage (bits good) [] [] [] []) (s:=stage [] (bits good) [] [] []) (a:=bits good)
    rfl rfl rfl rfl (by
      rintro (_|(p|(g|(_|u)))) n m
      · rfl
      · cases p <;> first | rfl | exact (n rfl).elim
      · cases g <;> first | rfl | exact (m rfl).elim
      · rfl
      · cases u; rfl)
  have admitted := Block.copy_exec (.inl LiveDescendantRadixMaskCm.maskPort : Port) rawMask (by nofun)
    (m:=stage [] (bits good) [] [] []) (s:=stage [] (bits good) (bits keys) [] []) keyMask rfl rfl (by
      rintro (_|(_|(g|(_|u)))) h
      · rfl
      · rfl
      · cases g <;> first | rfl | exact (h rfl).elim
      · rfl
      · cases u; rfl)
  have same : good.length=keys.length := by simp [good, keys, flags, decisions, requests]
  have intersection := gateLink.subrun (PrivateMaskConjunctionCm.exec good keys same)
    (m:=stage [] (bits good) (bits keys) [] []) (s:=stage [] (bits clean) [] [] [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|(_|(_|u)))) h; rfl; rfl; cases h; rfl; cases u; rfl)
  have selected := Block.copy_exec cleanMask countSrc (by nofun)
    (m:=stage [] (bits clean) [] [] []) (s:=stage [] (bits clean) [] (bits clean) []) (a:=bits clean)
    rfl rfl rfl (by
      rintro (_|(_|(_|(p|u)))) h
      · rfl
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases u; rfl)
  have countRun := DescendantMaskCountCm.counted clean 0
  simp only [Nat.zero_add] at countRun
  have measured := countLink.subrun countRun (m:=stage [] (bits clean) [] (bits clean) [])
    (s:=result live clean) (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|(_|(_|u)))) h; rfl; rfl; rfl; cases h; cases u; rfl)
  simpa only [qualify, readReceipts, orient, extract, saveSuccess, readKeyMask, both, readClean, count,
    qualifyFee, raw, good, clean, keys, mask, flags, List.length_map, bits, List.length_reverse] using
    ((((((copied.seq read).seq extracted).seq moved).seq admitted).seq intersection).seq selected).seq measured

theorem row_count {N : ℕ} (rs : List (Record N)) (certs : List PrivateCompletionMaskCm.Certificate) (lo hi : ℕ) :
    (mask rs certs lo hi).count true =
      (rs.filter (fun r => successful r.2 && (PrivateDescendantTagsCm.keys lo hi r.2).all
        (PrivateCompletionMaskCm.covered certs))).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have shape : mask (r::rs) certs lo hi =
        (successful r.2 && (PrivateDescendantTagsCm.keys lo hi r.2).all
          (PrivateCompletionMaskCm.covered certs)) :: mask rs certs lo hi := rfl
    rw [shape]
    cases h : (successful r.2 && (PrivateDescendantTagsCm.keys lo hi r.2).all
      (PrivateCompletionMaskCm.covered certs)) <;> simp [h, ih]

theorem mounted {N : ℕ} (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (rs : List (Record N)) (tags : List Tag) (lo hi w M : ℕ)
    (receiptRead : band (.inl (.inl CappedPrivateFirstBandCm.ledger)) = (batch (mainFrame lo hi) rs).reverse)
    (liveRequests : band LiveDescendantRadixMaskCm.requestPort = Survey.records (requests lo hi rs) 0)
    (liveCertificates : band LiveDescendantRadixMaskCm.certificatePort = (frames tags).reverse)
    (time : 30≤M) (fits : ∀ r ∈ rs, width (mainFrame lo hi r) ≤ M)
    (rowWidth : Survey.largest (requests lo hi rs) ≤ w) (numericWidth : w ≤ M)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys (requests lo hi rs) 0, k < 2^w)
    (ticketFit : (PrivateRadixQueriesCm.keys (requests lo hi rs) 0).length ≤ 2^w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records tags,
      PrivateRadixQueriesCm.primeKey c.1 < 2^w ∧ width (PrivateCompletionDictionaryCm.record c) ≤ M) :
    let certs := PrivateCompletionDictionaryCm.records tags
    let req := requests lo hi rs
    let clean := mask rs certs lo hi
    ∃ last,
      let actual := LiveDescendantRadixMaskCm.bank band
        (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs req) []
      block.Exec (start (LiveDescendantRadixMaskCm.bank band
        (DescendantInstalledRadixMaskCm.input LiveDescendantRadixMaskCm.blank w [] []) []))
        (result actual clean)
        (LiveDescendantRadixMaskCm.setupFee certs req+1+DescendantInstalledRadixMaskCm.fee w M certs req+1+
          qualifyFee (batch (mainFrame lo hi) rs) (flags rs) (decisions certs req) M) ∧
      result actual clean cleanCount =
        Compact.bin ((rs.filter (fun r => successful r.2 && (PrivateDescendantTagsCm.keys lo hi r.2).all
          (PrivateCompletionMaskCm.covered certs))).length) ∧
      result actual clean cleanMask = bits clean := by
  intro certs req clean
  obtain ⟨last, raw, actual⟩ := LiveDescendantRadixMaskCm.mounted band req tags w M liveRequests liveCertificates
    rowWidth numericWidth keyFit ticketFit certFit
  let after := LiveDescendantRadixMaskCm.bank band
    (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs req) []
  let before := LiveDescendantRadixMaskCm.bank band
    (DescendantInstalledRadixMaskCm.input LiveDescendantRadixMaskCm.blank w [] []) []
  have copied := liveLink.subrun raw (m:=start before) (s:=start after)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|(_|(_|u)))) h; cases h; rfl; rfl; rfl; cases u; rfl)
  have success := qualified after rs lo hi M certs time fits receiptRead actual
  exact ⟨last, copied.seq success, congrArg Compact.bin (row_count rs certs lo hi), rfl⟩

end SuccessfulDescendantMaskCm

#print axioms SuccessfulDescendantMaskCm.qualified
#print axioms SuccessfulDescendantMaskCm.row_count

#print axioms SuccessfulDescendantMaskCm.mounted
