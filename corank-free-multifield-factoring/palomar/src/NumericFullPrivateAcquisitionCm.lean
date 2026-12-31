/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateAcquisitionCm
public import PrivateArchiveCapMountCm
public import ScheduledPrivateClassGuardCm
public import FullPrivateAcquisitionCm
public import NumericFullPrivateTraceCm
public import NumericPrivateSharedBootCm
public import Batteries.Tactic.OpenPrivate
import all PrivateAcquisitionCm
import all PrivateArchiveCapMountCm
import all NumericPrivateSharedBootCm
import all NumericFullPrivateTraceCm
import all FullPrivateAcquisitionCm

public section

/-! Acquire the private archive on the original acquisition tapes.
Each completed row retains its reached exponents for signed recovery. -/
noncomputable section
namespace NumericFullPrivateAcquisitionCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open KalaiCompositeRow RamifiedTranslation
open MainPrivateScreenScan (Caps zeroCounts)
open ScheduledPrivateTraceCm (Visit jobs rawTree rawFrame station)
open NumericFullPrivateTraceCm (Trace)
open PrivateArrayQuotaMountCm (Query)
open BitTape.Private.Capture.Slot (discovered)
open PrivateAcquisitionCm (Prep Collector bank startTrace dropQueue)
open private shared prepared collector admitted stay calcFrames from PrivateAcquisitionCm

set_option maxRecDepth 30000
set_option maxHeartbeats 850000

abbrev Tape := FullPrivateAcquisitionCm.Tape
abbrev start := PrivateAcquisitionCm.start
abbrev finish := PrivateAcquisitionCm.finish

private def arrayPhase :=
  (prepared.subcall PrivateBootPreparationCm.block).draw.seq
    (collector.drawSub NumericFullPrivateTraceCm.block)

def block := (shared.drawSub NumericPrivateSharedBootCm.block).seq
  (Draw.Block.choose admitted arrayPhase stay)

theorem resumed (q : Query) (k : ℕ) (ctx : T) (caps : Caps)
    (I : Reduced q.N) {first used : List Bool} {drawWork arrayWork : ℕ}
    (arrived : NumericPrivateSharedBootCm.block.Exec
      (TreeIO.state (PrivateSharedBootCm.input q.N k ctx caps) true)
      (TreeIO.state (PrivateSharedBootCm.model ctx caps I) true) first drawWork)
    (out : Store Collector Cell) (empty : out (.inr false) = [])
    (recorded : NumericFullPrivateTraceCm.block.Exec
      (startTrace q.N (PrivateBootArrayCm.framesFor (PrivateSharedBootCm.model ctx caps I)
        (PrivateArrayQuotaMountCm.raw q))) out used arrayWork) :
    ∃ work, block.Exec (start q k ctx caps)
      (bank (dropQueue (PrivateBootPreparationCm.finish (PrivateSharedBootCm.model ctx caps I) q))
        (TreeIO.state (PrivateSharedBootCm.model ctx caps I) true) out) (first ++ used) work := by
  let model := PrivateSharedBootCm.model ctx caps I
  let init := PrivateBootPreparationCm.start model q
  let ready := PrivateBootPreparationCm.finish model q
  let sharedState := TreeIO.state model true
  let mid := bank init sharedState (startTrace q.N [])
  let loaded := bank ready sharedState (startTrace q.N [])
  have initial := shared.drawRun arrived (m := start q k ctx caps) (s := mid)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((i | j) | (k | d)) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases k <;> rfl
      · rcases d with (_ | b)
        · rfl
        · cases b <;> rfl)
  obtain ⟨_, generated⟩ := PrivateBootPreparationCm.exec model q
  have assembled := prepared.subrun generated (m := mid) (s := loaded)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (i | (_ | b))) h
      · cases h
      · cases i <;> rfl
      · rfl
      · cases b <;> rfl)
  have actual := collector.drawRun recorded
    (m := loaded) (s := bank (dropQueue ready) sharedState out)
    (by rintro (_ | b); rfl; cases b <;> rfl)
    (by rintro (_ | b); rfl; cases b <;> first | rfl | exact empty)
    (by
      rintro ((i | j) | (k | d)) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases k <;> rfl
      · rcases d with (_ | b)
        · cases h
        · cases b <;> first | rfl | cases h)
  have entered := Draw.Block.choose_yes (D := stay) (cond := admitted) rfl (assembled.draw.seq actual)
  exact ⟨_, by simpa only [block, arrayPhase, List.nil_append] using initial.seq entered⟩

theorem collect (q : Query) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k) (caps : Caps)
    (I : Reduced q.N) (vs : List (Visit I))
    (amount : vs.length = PrivateArrayQuotaMountCm.raw q)
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = zeroCounts)
    {coins middle tail : List Bool} (margin : BitXUncut.margin q.N ≤ middle.length)
    (sample : NumericPrivateDrawCm.cursor rh grh k q.N coins = (some I, middle))
    (trace : Trace rh grh k I caps vs middle tail) :
    ∃ last used work, coins = used ++ tail ∧
      block.Exec (start q k ctx caps) (finish q ctx caps I last (NumericFullPrivateTraceCm.rows vs)) used work := by
  obtain ⟨first, _, split, sharedRun⟩ := NumericPrivateSharedBootCm.run rh grh odd ctx caps margin sample
  obtain ⟨last, used, _, remains, collected⟩ :=
    NumericFullPrivateTraceCm.accepted rh grh odd installed ctx key trace false []
  have supplied := calcFrames q ctx caps I vs amount fixed
  rw [supplied, List.nil_append] at collected
  obtain ⟨work, step⟩ := resumed q k ctx caps I sharedRun _ rfl collected
  exact ⟨last, first ++ used, work, by rw [split, remains, List.append_assoc], step⟩

@[expose] def exhausted (q : Query) :=
  bank (PrivateBootPreparationCm.start .nil q) (TreeIO.state .nil false) (startTrace q.N [])

theorem shared_exhausted (q : Query) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (ctx : T) (caps : Caps) {coins tail : List Bool} (margin : BitXUncut.margin q.N ≤ tail.length)
    (sample : NumericPrivateDrawCm.cursor rh grh k q.N coins = (none, tail)) :
    ∃ used work, coins = used ++ tail ∧ block.Exec (start q k ctx caps) (exhausted q) used work := by
  obtain ⟨used,_,split,drawn⟩ := NumericPrivateSharedBootCm.run rh grh odd ctx caps margin sample
  have reached := shared.drawRun drawn (m := start q k ctx caps) (s := exhausted q)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((i | j) | (k | d)) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases k <;> first | rfl | cases h
      · rcases d with (_ | b)
        · rfl
        · cases b <;> rfl)
  have off : admitted (peek (exhausted q)) = false := rfl
  have idle : stay.Exec (exhausted q) (exhausted q) [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have stop := Draw.Block.choose_no (P := arrayPhase) (cond := admitted) off idle
  exact ⟨used,_,split,by simpa only [block,List.append_nil] using reached.seq stop⟩

@[expose] def found (q : Query) (ctx : T) (caps : Caps) (I : Reduced q.N) (d : ℕ)
    (rows : List TenScreenPrivateParityCm.Row) :=
  let model := PrivateSharedBootCm.model ctx caps I
  bank (dropQueue (PrivateBootPreparationCm.finish model q)) (TreeIO.state model true)
    (ScheduledPrivateTraceCm.bank (ScheduledPrivateFactorCm.foundStation q.N (discovered model d) rows) []
      (TreeIO.tape (num q.N)))

theorem raw_factor (q : Query) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k) (caps : Caps)
    (I J : Reduced q.N) (vs : List (Visit I))
    (room : vs.length < PrivateArrayQuotaMountCm.raw q)
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = zeroCounts)
    (eligible : zeroCounts.rows < caps.rows) (d : ℕ) (hit : BitTape.Private.Endpoint.result I J = .factor d)
    {coins afterShared beforeFactor tail : List Bool}
    (margin : BitXUncut.margin q.N ≤ afterShared.length)
    (sample : NumericPrivateDrawCm.cursor rh grh k q.N coins = (some I, afterShared))
    (trace : Trace rh grh k I caps vs afterShared beforeFactor)
    (lastMargin : BitXUncut.margin q.N ≤ tail.length)
    (lastDraw : NumericPrivateDrawCm.cursor rh grh k q.N beforeFactor = (some J, tail)) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (start q k ctx caps) (found q ctx caps I d (NumericFullPrivateTraceCm.rows vs)) used work := by
  let model := PrivateSharedBootCm.model ctx caps I
  let raw := PrivateArrayQuotaMountCm.raw q
  let rest := PrivateBootArrayCm.framesFor model (raw - (vs.length+1))
  have frames : PrivateBootArrayCm.framesFor model raw =
      jobs ctx caps vs ++ (rawFrame (rawTree I ctx caps 0 0 zeroCounts) ++ rest) :=
    ScheduledPrivateConstantFramesCm.factor_frames ctx caps zeroCounts vs raw fixed room
  obtain ⟨first,_,split,sharedRun⟩ := NumericPrivateSharedBootCm.run rh grh odd ctx caps margin sample
  obtain ⟨used,_,suffix,stopped⟩ := NumericFullPrivateTraceCm.factor rh grh odd installed ctx key
    trace false [] J 0 0 zeroCounts eligible d hit rest lastMargin lastDraw
  rw [← frames, List.nil_append] at stopped
  obtain ⟨work,all⟩ := resumed q k ctx caps I sharedRun _ rfl stopped
  exact ⟨first++used,work,by rw [split,suffix,List.append_assoc],all⟩

theorem proper_factor {N u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (shape : N = u*v)
    (I J : Reduced N)
    (unit : IsUnit ((canonical (classEquiv (shape ▸ I))).norm : A u v))
    (d : ℕ) (hit : BitTape.Private.Endpoint.result I J = .factor d) : BitXHeap.Safe N d := by
  subst N
  exact (ScheduledPrivateClassGuardCm.early_factor_proper I J unit d hit).1

/-- The capped reader consumes the actual augmented ledger and the
numerical quota in their inherited acquisition slots. -/
theorem cap_exec (q : Query) (ctx : T) (caps : Caps) (I : Reduced q.N) (last : Bool)
    (rows : List TenScreenPrivateParityCm.Row) :
    let acquired := finish q ctx caps I last rows
    let cut := rows.take (PrivateArrayQuotaMountCm.target q)
    let next := PrivateArchiveCapMountCm.live acquired (TreeIO.tape (PrivateQuotaPortsCm.quotas q))
      (PrivateArchiveCapCm.stream cut).reverse
    ∃ work, PrivateArchiveCapMountCm.block.Exec (PrivateArchiveCapMountCm.bank acquired [] [] [] [])
      (PrivateArchiveCapMountCm.bank next (Compact.bin (PrivateArrayQuotaMountCm.target q))
        (Compact.bin (PrivateQuotaPortsCm.retained q)) (Arena.tally (PrivateArrayQuotaMountCm.target q - rows.length))
        (PrivateArchiveCapCm.stream (rows.drop (PrivateArrayQuotaMountCm.target q)))) work := by
  apply PrivateArchiveCapMountCm.exec (finish q ctx caps I last rows) q rows rfl
  change (ChronologicalPrivateSlotCm.privateStream rows).reverse = (PrivateArchiveCapCm.stream rows).reverse
  simp only [ChronologicalPrivateSlotCm.privateStream, PrivateArchiveCapCm.stream, PrivateArchiveCapCm.encode,
    BitTape.Packing.batch, List.flatMap_map]

/-- The cap selects the same records from the augmented ledger and
from the completion entries that will feed the sparse prefix. -/
theorem capped_source (q : Query) {I : Reduced q.N} (vs : List (Visit I))
    (complete : Fin vs.length → Bool) :
    CompletedPrivatePrefixCm.allRows
      ((NumericFullPrivateTraceCm.entries vs complete).take (PrivateArrayQuotaMountCm.target q)) =
      (NumericFullPrivateTraceCm.rows vs).take (PrivateArrayQuotaMountCm.target q) := by
  simpa only [CompletedPrivatePrefixCm.allRows, List.map_take] using
    congrArg (List.take (PrivateArrayQuotaMountCm.target q)) (NumericFullPrivateTraceCm.source_rows vs complete)

end NumericFullPrivateAcquisitionCm

#print axioms NumericFullPrivateAcquisitionCm.collect
#print axioms NumericFullPrivateAcquisitionCm.shared_exhausted
#print axioms NumericFullPrivateAcquisitionCm.raw_factor
#print axioms NumericFullPrivateAcquisitionCm.proper_factor
#print axioms NumericFullPrivateAcquisitionCm.cap_exec
#print axioms NumericFullPrivateAcquisitionCm.capped_source
