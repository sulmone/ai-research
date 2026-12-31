/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateSharedBootCm
public import PrivateBootPreparationCm
public import ScheduledPrivateFactorCm
public import ScheduledPrivateConstantFramesCm

public section

/-! Draw the shared class, physically make the scheduled raw frames,
and run the chronological private collector on its unread suffix. -/
noncomputable section
namespace PrivateAcquisitionCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps zeroCounts)
open ScheduledPrivateTraceCm (Visit Trace jobs kept station)
open PrivateArrayQuotaMountCm (Query)

set_option maxRecDepth 30000
set_option maxHeartbeats 5800000

abbrev Prep := PrivateBootPreparationCm.Tape
abbrev Collector := ScheduledPrivateTraceCm.Tape
abbrev Tape := Prep ⊕ (Pair.Port ⊕ Collector)

private def boot : Prep := .inl .boot
private def queue : Prep := .inl .jobs

@[expose] def bank (p : Store Prep Cell) (s : Store Pair.Port Cell) (c : Store Collector Cell) :
    Store Tape Cell
  | .inl i => p i
  | .inr (.inl .x) => []
  | .inr (.inl i) => s i
  | .inr (.inr (.inr false)) => []
  | .inr (.inr i) => c i

private def shared : Link Pair.Port Tape where
  toSlot | .x => some (.inl boot) | i => some (.inr (.inl i))
  fromSlot | .inl (.inl .boot) => some .x | .inr (.inl .x) => none | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((i | j) | (k | c)) m h
    · cases i <;> cases h
      rfl
    · cases h
    · cases k <;> cases h <;> rfl
    · cases h

private def prepared : Link Prep Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def collector : Link Collector Tape where
  toSlot
    | .inr false => some (.inl queue)
    | i => some (.inr (.inr i))
  fromSlot
    | .inl (.inl .jobs) => some (.inr false)
    | .inr (.inr (.inr false)) => none
    | .inr (.inr i) => some i
    | _ => none
  forward := by
    rintro (_ | b) j h
    · cases h; rfl
    · cases b <;> cases h <;> rfl
  backward := by
    rintro ((i | _) | (_ | (c | b))) j h
    · cases i <;> cases h
      rfl
    · cases h
    · cases h
    · cases h
      rfl
    · cases b with
      | false => cases h
      | true => cases h; rfl

private def admitted (v : View Tape Cell) := (v (.inr (.inl .second))).isSome
private def stay := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw
private def arrayPhase :=
  (prepared.subcall PrivateBootPreparationCm.block).draw.seq
    (collector.drawSub ScheduledPrivateFactorCm.block)

def block := (shared.drawSub PrivateSharedBootCm.block).seq
  (Draw.Block.choose admitted arrayPhase stay)

@[expose] def startTrace (N : ℕ) (todo : List Cell) : Store Collector Cell :=
  ScheduledPrivateTraceCm.bank (station N false []) todo (TreeIO.tape (num N))

@[expose] def dropQueue (m : Store Prep Cell) : Store Prep Cell
  | .inl .jobs => []
  | i => m i

@[expose] def start (q : Query) (k : ℕ) (ctx : T) (caps : Caps) :=
  let packet := PrivateSharedBootCm.input q.N k ctx caps
  bank (PrivateBootPreparationCm.start packet q)
    (TreeIO.state packet true) (startTrace q.N [])

private theorem calcFrames (q : Query) (ctx : T) (caps : Caps) (I : Reduced q.N)
    (vs : List (Visit I)) (amount : vs.length = PrivateArrayQuotaMountCm.raw q)
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = zeroCounts) :
    jobs ctx caps vs = PrivateBootArrayCm.framesFor (PrivateSharedBootCm.model ctx caps I)
      (PrivateArrayQuotaMountCm.raw q) := by
  rw [ScheduledPrivateConstantFramesCm.jobs_eq ctx caps zeroCounts vs fixed, amount]
  rfl

theorem resumed (q : Query) (k : ℕ) (ctx : T) (caps : Caps)
    (I : Reduced q.N) {first used : List Bool} {drawWork arrayWork : ℕ}
    (arrived : PrivateSharedBootCm.block.Exec
      (TreeIO.state (PrivateSharedBootCm.input q.N k ctx caps) true)
      (TreeIO.state (PrivateSharedBootCm.model ctx caps I) true) first drawWork)
    (out : Store Collector Cell) (empty : out (.inr false) = [])
    (recorded : ScheduledPrivateFactorCm.block.Exec
      (startTrace q.N (PrivateBootArrayCm.framesFor (PrivateSharedBootCm.model ctx caps I)
        (PrivateArrayQuotaMountCm.raw q))) out used arrayWork) :
    ∃ work, block.Exec (start q k ctx caps)
      (bank (dropQueue (PrivateBootPreparationCm.finish (PrivateSharedBootCm.model ctx caps I) q))
        (TreeIO.state (PrivateSharedBootCm.model ctx caps I) true) out) (first ++ used) work := by
  let model := PrivateSharedBootCm.model ctx caps I
  let init := PrivateBootPreparationCm.start model q
  let ready := PrivateBootPreparationCm.finish model q
  let s := TreeIO.state model true
  let mid := bank init s (startTrace q.N [])
  let loaded := bank ready s (startTrace q.N [])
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
  have prep := prepared.subrun generated (m := mid) (s := loaded)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (i | (_ | b))) h
      · cases h
      · cases i <;> rfl
      · rfl
      · cases b <;> rfl)
  have actual := collector.drawRun recorded
    (m := loaded) (s := bank (dropQueue ready) s out)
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
  have entered := Draw.Block.choose_yes (D := stay) (cond := admitted) rfl (prep.draw.seq actual)
  exact ⟨_, by simpa only [block, arrayPhase, List.nil_append] using initial.seq entered⟩


@[expose] def finish (q : Query) (ctx : T) (caps : Caps) (I : Reduced q.N) (last : Bool)
    (rows : List TenScreenPrivateParityCm.Row) :=
  let model := PrivateSharedBootCm.model ctx caps I
  bank (dropQueue (PrivateBootPreparationCm.finish model q)) (TreeIO.state model true)
    (ScheduledPrivateTraceCm.bank (station q.N last rows) [] (TreeIO.tape (num q.N)))

theorem collect (q : Query) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k) (caps : Caps)
    (I : Reduced q.N) (vs : List (Visit I))
    (amount : vs.length = PrivateArrayQuotaMountCm.raw q)
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = zeroCounts)
    {coins middle tail : List Bool} (margin : BitXUncut.margin q.N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k q.N coins = (some I, middle))
    (trace : Trace rh grh k I caps vs middle tail) :
    ∃ last used work, coins = used ++ tail ∧
      block.Exec (start q k ctx caps) (finish q ctx caps I last (kept vs)) used work := by
  obtain ⟨first, _, split, sharedRun⟩ := PrivateSharedBootCm.run rh grh odd ctx caps margin sample
  obtain ⟨last, used, _, remains, collected⟩ :=
    ScheduledPrivateFactorCm.accepted rh grh odd installed ctx key trace false []
  have provided := calcFrames q ctx caps I vs amount fixed
  rw [provided, List.nil_append] at collected
  obtain ⟨work, step⟩ := resumed q k ctx caps I sharedRun _ rfl collected
  exact ⟨last, first ++ used, work, by rw [split, remains, List.append_assoc], step⟩

end PrivateAcquisitionCm

#print axioms PrivateAcquisitionCm.resumed
#print axioms PrivateAcquisitionCm.collect
