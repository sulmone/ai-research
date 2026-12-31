/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SuccessfulDescendantMaskCm
public import Batteries.Tactic.OpenPrivate
import all SuccessfulDescendantMaskCm

@[expose] public section

/-! The cached filter bounds in the sealed receipt need not equal the
current completion query bounds. Read only its outcome at that ordinal. -/
noncomputable section
namespace SuccessfulDescendantBitsCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame)
open TreeIO (width)
open MainOutcomeBitsCm (flags)
open SuccessfulDescendantMaskCm (Live Port bank start result receiptPort qualify qualifyFee cleanMask cleanCount)
open private scratch receiptWire rawMask countSrc flipLink walkLink gateLink countLink
  readReceipts orient extract saveSuccess readKeyMask both readClean count from SuccessfulDescendantMaskCm

set_option maxRecDepth 33000
set_option maxHeartbeats 4500000

local instance : DecidableEq Port := Classical.decEq _

theorem qualified {N : ℕ} (live : Store Live Cell) (rs : List (Record N)) (lo hi M : ℕ)
    (keys : List Bool) (keysCount : keys.length = rs.length) (time : 30≤M)
    (fits : ∀ r ∈ rs, width (mainFrame lo hi r) ≤ M)
    (receipts : live receiptPort = (batch (mainFrame lo hi) rs).reverse)
    (keyMask : live LiveDescendantRadixMaskCm.maskPort = bits keys) :
    qualify.Exec (start live) (result live (List.zipWith (·&&·) (flags rs) keys))
      (qualifyFee (batch (mainFrame lo hi) rs) (flags rs) keys M) := by
  let raw := batch (mainFrame lo hi) rs
  let good := flags rs
  let clean := List.zipWith (·&&·) good keys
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
  have same : good.length=keys.length := by simp [good, flags, keysCount]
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
    qualifyFee, raw, good, clean, flags, List.length_map, bits, List.length_reverse] using
    ((((((copied.seq read).seq extracted).seq moved).seq admitted).seq intersection).seq selected).seq measured

end SuccessfulDescendantBitsCm

#print axioms SuccessfulDescendantBitsCm.qualified
