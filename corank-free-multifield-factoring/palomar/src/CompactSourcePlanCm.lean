/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactSourceArchivePlanCm
public import FreshSetupEntryCm
public import BitTapePackWire
public import BitTapeRationalBranch
public import Batteries.Tactic.OpenPrivate
import all BitTapePackWire
import all BitTapeRationalBranch
public import FieldArchiveDecodeCm
import all FieldArchiveDecodeCm
public import FreshSetupPhaseCm
import all FreshSetupPhaseCm
import all CompactSourceTemplateCm
import all LedgerSelectedRowsCm

public section

/-! Copy the compact setup's installed book, actual header and field
archive into the source-template builder. An invalid archive decoder
returns with an empty row tape and clears the readiness flag. -/
noncomputable section
namespace CompactSourcePlanCm

open BitTape BitXCode
open TreeIO (tape state)
open CompactSourceTemplateCm (Window)
open FieldArchiveDecodeCm (PC)

set_option maxHeartbeats 2300000
set_option maxRecDepth 29000

abbrev DecoderTape := FieldArchiveDecodeCm.Tape
abbrev dBank (a b c d : List Cell) := FieldArchiveDecodeCm.bank a b c d

@[expose] def decodeRule (p : PC) (heads : View DecoderTape Cell) :=
  if p = .invalid then (.done, fun _ => Cmd.stay) else FieldArchiveDecodeCm.rule p heads

theorem decode_stops : Stopped decodeRule .done := fun _ => rfl

private theorem invalid_fixed {p q : PC} {m s : Store DecoderTape Cell} {n : ℕ}
    (run : Runs FieldArchiveDecodeCm.rule p m q s n) (bad : p = .invalid) :
    q = .invalid ∧ s = m := by
  induction run with
  | refl _ _ => exact ⟨bad, rfl⟩
  | @single p m q s e =>
    subst p
    change (PC.invalid, m) = _ at e
    cases e
    exact ⟨rfl, rfl⟩
  | trans _ _ ih later =>
    obtain ⟨stopped, unchanged⟩ := ih bad
    obtain ⟨final, preserved⟩ := later stopped
    exact ⟨final, preserved.trans unchanged⟩
  | mono _ _ ih => exact ih bad

private theorem decode_prefix {p q : PC} {m s : Store DecoderTape Cell} {n : ℕ}
    (run : Runs FieldArchiveDecodeCm.rule p m q s n) (live : p ≠ .invalid) :
    Runs decodeRule p m q s n := by
  induction run with
  | refl _ _ => exact .refl _ _
  | single reached =>
    apply Runs.single
    simpa only [step, decodeRule, ite_eq_right live] using reached
  | @trans p m r s q t a b first second ih later =>
    by_cases rejected : r = .invalid
    · obtain ⟨done, same⟩ := invalid_fixed second rejected
      rw [← rejected] at done
      rw [done, same]
      exact (ih live).mono (Nat.le_add_right _ _)
    · exact (ih live).trans (later rejected)
  | mono _ budget ih => exact (ih live).mono budget

private def decodeRaw := (Sweep.identity DecoderTape).call decodeRule .next .done decode_stops

def decoder :=
  (((decodeRaw.seq (Block.clear .source)).seq (Block.clear .pending)).seq (Block.clear .reverse))

@[expose] def cleanupFee (src pending rev : List Cell) := src.length + pending.length + rev.length + 9

private theorem decoded {before : Store DecoderTape Cell} {src pending rev out : List Cell} {cost : ℕ}
    (run : Runs decodeRule .next before .done (dBank src pending rev out) cost) :
    decoder.Exec before (dBank [] [] [] out) (cost + cleanupFee src pending rev) := by
  have raw := (Sweep.identity DecoderTape).invoke decode_stops run (fun _ => rfl) (fun _ => rfl)
    (by intro i h; cases h)
  have a := Block.clear_exec .source (m := dBank src pending rev out) (s := dBank [] pending rev out)
    (a := src) rfl rfl (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have b := Block.clear_exec .pending (m := dBank [] pending rev out) (s := dBank [] [] rev out)
    (a := pending) rfl rfl (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have c := Block.clear_exec .reverse (m := dBank [] [] rev out) (s := dBank [] [] [] out)
    (a := rev) rfl rfl (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  exact (((raw.seq a).seq b).seq c).mono (by unfold cleanupFee; omega)

open private collect flush from FieldArchiveDecodeCm

@[expose] def decodeFee (xs : List T) := 2 * TreeIO.width (FieldArchiveDecodeCm.listTree xs) + xs.length + 10

theorem decode_valid (xs : List T) :
    decoder.Exec (dBank (FieldArchiveDecodeCm.archive xs) [] [] [])
      (dBank [] [] [] (tape (FieldArchiveDecodeCm.listTree xs))) (decodeFee xs) := by
  have raw : Runs FieldArchiveDecodeCm.rule .next (dBank (FieldArchiveDecodeCm.archive xs) [] [] [])
      .done (dBank [] [] [] (tape (FieldArchiveDecodeCm.listTree xs)))
      (2 * TreeIO.width (FieldArchiveDecodeCm.listTree xs) + xs.length + 1) := by
    have first := collect xs []
    rw [List.append_nil] at first
    have last := flush (TreeIO.tape (FieldArchiveDecodeCm.listTree xs)).reverse []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse, TreeIO.tape_len] at last
    exact (first.trans last).mono (by omega)
  simpa only [decodeFee, cleanupFee, List.length_nil, Nat.zero_add, Nat.add_assoc] using
    decoded (decode_prefix raw (by decide))

theorem decode_invalid {source src pending rev : List Cell} {cost : ℕ}
    (bad : Runs FieldArchiveDecodeCm.rule .next (dBank source [] [] [])
      .invalid (dBank src pending rev []) cost) :
    decoder.Exec (dBank source [] [] []) (dBank [] [] [] []) (cost + 1 + cleanupFee src pending rev) := by
  have stop : Runs decodeRule .invalid (dBank src pending rev []) .done (dBank src pending rev []) 1 :=
    Runs.one rfl (by intro i; cases i <;> rfl)
  exact decoded ((decode_prefix bad (by decide)).trans stop)

abbrev Tape := FreshSetupEntryCm.Tape ⊕ Pair.Port

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def archivePort : FreshSetupEntryCm.Tape := .inl (.inr (.inr none))
@[expose] def bookPort : FreshSetupEntryCm.Tape := .inl (.inr (.inl (.inl .x)))
@[expose] def headerPort : FreshSetupEntryCm.Tape := .inl (.inr (.inl (.inr (some false))))

@[expose] def bank (setup : Store FreshSetupEntryCm.Tape Cell) (x arg window flag : List Cell) : Store Tape Cell :=
  Sum.elim setup (Pair.setup x arg window flag)

private def copyPart (part : FreshSetupEntryCm.Tape) :=
  Block.copy (Sum.inl part : Tape) (.inr .arg) Sum.inl_ne_inr

private theorem copy_run (s : Store FreshSetupEntryCm.Tape Cell) (part : FreshSetupEntryCm.Tape)
    (x window flag : List Cell) :
    (copyPart part).Exec (bank s x [] window flag) (bank s x (s part) window flag)
      (3 * (s part).length + 4) := by
  apply Block.copy_exec (m := bank s x [] window flag)
    (s := bank s x (s part) window flag) (a := s part) (Sum.inl part) (.inr .arg)
    Sum.inl_ne_inr rfl rfl rfl
  rintro (_ | p) h
  · rfl
  · cases p <;> first | rfl | exact (h rfl).elim

private def decoderLink : Link DecoderTape Tape where
  toSlot | .source => some (.inr .arg) | .output => some (.inr .x) | _ => none
  fromSlot | .inr .arg => some .source | .inr .x => some .output | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_ | p) i h
    · cases h
    · cases p <;> cases h <;> rfl

private def readArchive := (copyPart archivePort).seq (decoderLink.subcall decoder)

private theorem archive_run (s : Store FreshSetupEntryCm.Tape Cell) (window result : List Cell)
    {cost : ℕ} (run : decoder.Exec (dBank (s archivePort) [] [] []) (dBank [] [] [] result) cost) :
    readArchive.Exec (bank s [] [] window []) (bank s result [] window [])
      (3 * (s archivePort).length + 4 + 1 + cost) := by
  have mounted := decoderLink.subrun run (m := bank s [] (s archivePort) window [])
    (s := bank s result [] window []) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_ | p) h
      · rfl
      · cases p <;> first | rfl | cases h)
  exact (copy_run s archivePort [] window []).seq mounted

private def catLink (src : Pair.Port) (different : src ≠ .x) : Link BitTape.Packing.Once.Port Tape where
  toSlot | .x => some (.inr src) | .out => some (.inr .x)
  fromSlot
    | .inl _ => none
    | .inr i => if i = src then some .x else if i = .x then some .out else none
  forward := by
    intro i j h
    cases i with
    | x => cases h; simp
    | out => cases h; simp [Ne.symm different]
  backward := by
    rintro (_ | p) i h
    · cases h
    · change (if p = src then some BitTape.Packing.Once.Port.x
        else if p = .x then some .out else none) = some i at h
      split_ifs at h <;> cases h <;> simp_all

private def pushPair := Order.Control.one (fun (_ : View Tape Cell) p =>
  match p with | .inr .x => .push (.bit false) | _ => .stay)

private theorem prefix_run (s : Store FreshSetupEntryCm.Tape Cell) (data window : List Cell) :
    pushPair.Exec (bank s data [] window []) (bank s (.bit false :: data) [] window []) 1 := by
  apply Order.Control.exec
  rintro (_ | p)
  · rfl
  · cases p <;> rfl

private def addPart (part : FreshSetupEntryCm.Tape) :=
  ((copyPart part).seq ((catLink .arg (by decide)).subcall BitTape.Packing.Wire.Cat.block)).seq pushPair

private theorem add_run (s : Store FreshSetupEntryCm.Tape Cell) (part : FreshSetupEntryCm.Tape)
    (data window : List Cell) :
    (addPart part).Exec (bank s data [] window []) (bank s (.bit false :: (s part ++ data)) [] window [])
      (5 * (s part).length + 9) := by
  have joined := (catLink .arg (by decide)).subrun (BitTape.Packing.Wire.Cat.exec (s part) data)
    (m := bank s data (s part) window []) (s := bank s (s part ++ data) [] window [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | p) h
      · rfl
      · cases p <;> first | rfl | cases h)
  exact ((copy_run s part data window []).seq joined).seq (prefix_run s _ window) |>.mono (by omega)

private def addWindow := ((catLink .first (by decide)).subcall BitTape.Packing.Wire.Cat.block).seq pushPair

private theorem window_run (s : Store FreshSetupEntryCm.Tape Cell) (data window : List Cell) :
    addWindow.Exec (bank s data [] window []) (bank s (.bit false :: (window ++ data)) [] [] [])
      (2 * window.length + 4) := by
  have joined := (catLink .first (by decide)).subrun (BitTape.Packing.Wire.Cat.exec window data)
    (m := bank s data [] window []) (s := bank s (window ++ data) [] [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | p) h
      · rfl
      · cases p <;> first | rfl | cases h)
  exact joined.seq (prefix_run s _ [])

private def arm := Order.Control.one (fun (_ : View Tape Cell) p =>
  match p with | .inr .second => .push (.bit true) | _ => .stay)

private def pairLink : Link Pair.Port Tape where
  toSlot p := some (.inr p)
  fromSlot | .inr p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_ | _) i h
    · cases h
    · cases h; rfl

def build := ((((addPart bookPort).seq (addPart headerPort)).seq addWindow).seq arm).seq
  (pairLink.subcall CompactSourceArchivePlanCm.block)

@[expose] def prepareFee (s : Store FreshSetupEntryCm.Tape Cell) (window : List Cell) (project : ℕ) :=
  5 * (s bookPort).length + 9 + 1 +
    (5 * (s headerPort).length + 9) + 1 + (2 * window.length + 4) + 1 + 1 + 1 + project

theorem build_exec (s : Store FreshSetupEntryCm.Tape Cell)
    (w : Window) (header book rows out : T) (active : Bool) {cost : ℕ}
    (headerOnTape : s headerPort = tape header) (bookOnTape : s bookPort = tape book)
    (ran : CompactSourceArchivePlanCm.block.Exec
      (state (CompactSourceArchivePlanCm.input w header book rows) true) (state out active) cost) :
    build.Exec (bank s (tape rows) [] (tape w.tree) [])
      (bank s (tape out) [] [] (Compact.bin active.toNat)) (prepareFee s (tape w.tree) cost) := by
  set withBook := Cell.bit false :: (s bookPort ++ tape rows)
  set withHeader := Cell.bit false :: (s headerPort ++ withBook)
  set withWindow := Cell.bit false :: (tape w.tree ++ withHeader)
  have b := add_run s bookPort (tape rows) (tape w.tree)
  have h := add_run s headerPort withBook (tape w.tree)
  have win := window_run s withHeader (tape w.tree)
  have packed : withWindow = tape (CompactSourceArchivePlanCm.input w header book rows) := by
    simp [withWindow, withHeader, withBook, headerOnTape, bookOnTape, CompactSourceArchivePlanCm.input,
      tape, TreeIO.word, bits]
  have start : arm.Exec (bank s withWindow [] [] []) (bank s withWindow [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | i)
    · rfl
    · cases i <;> rfl
  have done := pairLink.subrun ran (m := bank s withWindow [] [] [.bit true])
    (s := bank s (tape out) [] [] (Compact.bin active.toNat))
    (by intro i; cases i <;> first | rfl | exact packed.symm)
    (by intro i; cases i <;> rfl)
    (by rintro (_ | _) e <;> first | rfl | cases e)
  exact (((b.seq h).seq win).seq start).seq done

private def hasRows (view : View Tape Cell) := (view (.inr .x)).isSome
private def decline := Block.clear (.inr .first : Tape)

def block := readArchive.seq (Rational.Branch.choose hasRows build decline)

theorem valid_archive (s : Store FreshSetupEntryCm.Tape Cell) (w : Window)
    (header book : T) (rows : List T) {out : T} {active : Bool} {cost : ℕ}
    (archiveOnTape : s archivePort = FieldArchiveDecodeCm.archive rows)
    (headerOnTape : s headerPort = tape header) (bookOnTape : s bookPort = tape book)
    (project : CompactSourceArchivePlanCm.block.Exec
      (state (CompactSourceArchivePlanCm.input w header book (FieldArchiveDecodeCm.listTree rows)) true)
      (state out active) cost) :
    block.Exec (bank s [] [] (tape w.tree) [])
      (bank s (tape out) [] [] (Compact.bin active.toNat))
      (3 * (s archivePort).length + 4 + 1 + decodeFee rows + 1 +
        (prepareFee s (tape w.tree) cost + 2)) := by
  have decodedRows := decode_valid rows
  rw [← archiveOnTape] at decodedRows
  have decoded := archive_run s (tape w.tree) _ decodedRows
  have checked := build_exec s w header book _ out active headerOnTape bookOnTape project
  have present : hasRows (peek (bank s (tape (FieldArchiveDecodeCm.listTree rows)) [] (tape w.tree) [])) = true := by
    cases h : FieldArchiveDecodeCm.listTree rows <;> rfl
  exact decoded.seq (Rational.Branch.choose_yes (D := decline) present checked)

theorem malformed_archive (s : Store FreshSetupEntryCm.Tape Cell) (w : Window)
    {src pending rev : List Cell} {cost : ℕ}
    (bad : Runs FieldArchiveDecodeCm.rule .next (dBank (s archivePort) [] [] [])
      .invalid (dBank src pending rev []) cost) :
    block.Exec (bank s [] [] (tape w.tree) []) (bank s [] [] [] [])
      (3 * (s archivePort).length + 4 + 1 + (cost + 1 + cleanupFee src pending rev) + 1 +
        ((tape w.tree).length + 2 + 2)) := by
  have decoded := archive_run s (tape w.tree) [] (decode_invalid bad)
  have rejected : decline.Exec (bank s [] [] (tape w.tree) []) (bank s [] [] [] [])
      ((tape w.tree).length + 2) :=
    Block.clear_exec (.inr .first : Tape)
      (m := bank s [] [] (tape w.tree) []) (s := bank s [] [] [] []) (a := tape w.tree)
      rfl rfl (by
        rintro (_ | i) different
        · rfl
        · cases i <;> first | rfl | exact (different rfl).elim)
  exact decoded.seq (Rational.Branch.choose_no (P := build) rfl rejected)

open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open BitYProbeCount (access)
open private reverse_rows from FreshSetupPhaseCm

@[expose] def installed {N n m Q r : ℕ} (P : FieldSlot m → Proposal N n) (seed : T)
    (book : Option (LateUniformProbeFamily.Tuple P)) (probeBits : List Bool) (rows : List T)
    (publicState : Store Compact.Stack Cell) (middle count : List Cell) : Store FreshSetupEntryCm.Tape Cell :=
  FreshSetupEntryCm.bank publicState
    (FreshSetupPhaseCm.output (SharedSlotTapeCm.header N n Q r seed)
      (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded P book) false)
      (LiveSharedPoolCm.archiveRows rows [])) middle count

private theorem archive_exact {N n m Q r : ℕ} (P : FieldSlot m → Proposal N n) (seed : T)
    (book : Option (LateUniformProbeFamily.Tuple P)) (probeBits : List Bool) (rows : List T)
    (publicState : Store Compact.Stack Cell) (middle count : List Cell) :
    (installed (Q := Q) (r := r) P seed book probeBits rows publicState middle count) archivePort =
      FieldArchiveDecodeCm.archive (rows.reverse.map fun y => .pair y .nil) := by
  change LiveSharedPoolCm.archiveRows rows [] = _
  simp only [LiveSharedPoolCm.archiveRows, FieldArchiveDecodeCm.archive, List.flatMap_map, List.append_nil]
  rfl

/-- Read the actual compact setup tapes and create one source request
for the first accepted field. The coefficient closure comes from
that field's saved physical record. -/
theorem installed_ready {N n m Q r cap : ℕ} (P : FieldSlot m → Proposal N n) (seed : T)
    (book : LateUniformProbeFamily.Tuple P) (probeBits : List Bool)
    (publicState : Store Compact.Stack Cell) (middle count : List Cell)
    (w : Window) {outs : List (Outcome N (Accepted n))} {rows : List T}
    {a : Accepted n} {tail : List (Accepted n)}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (nonempty : AcceptedFieldArchiveCm.accepted outs.reverse = a :: tail)
    (knownPrime : NativeLiteralPrimeTest.test w.prime = true) (unit : Q.Coprime w.prime) :
    let s := installed (Q := Q) (r := r) P seed (some book) probeBits rows publicState middle count
    ∃ selectedTree price, let f := CompactSourceArchivePlanCm.field w N n Q r selectedTree
      PricedRow n (access (n + 3) + 20) a selectedTree ∧
      block.Exec (bank s [] [] (tape w.tree) [])
        (bank s (tape (CompactSourceTemplateCm.packet f)) [] [] [.bit true]) price := by
  intro s
  let encoded := Wave3GCompactProbeMount.encoded P (some book)
  let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
  have live : CompactSourceArchivePlanCm.usable encoded := by
    refine ⟨rfl, rfl, ?_⟩
    intro h
    change T.pair BitTape.Probe.Cache.choose _ = .nil at h
    cases h
  obtain ⟨selectedTree, priced, projected⟩ := CompactSourceArchivePlanCm.selected
    (Q := Q) (r := r) w seed encoded live (reverse_rows rowMatch)
      (by simpa only [List.length_reverse] using size) nonempty
  let f := CompactSourceArchivePlanCm.field w N n Q r selectedTree
  have good : CompactSourceTemplateCm.allowed f := ⟨knownPrime, unit⟩
  change CompactSourceArchivePlanCm.block.Exec
    (state (CompactSourceArchivePlanCm.input w header encoded (AcceptedFieldArchiveCm.cells rows.reverse)) true)
    (state (CompactSourceTemplateCm.output f).left (decide (CompactSourceTemplateCm.allowed f))) _ at projected
  rw [CompactSourceTemplateCm.output, ite_eq_left good, decide_eq_true good] at projected
  exact ⟨selectedTree, _, priced,
    valid_archive s w header encoded (rows.reverse.map fun y => .pair y .nil)
      (archive_exact P seed (some book) probeBits rows publicState middle count)
      rfl rfl projected⟩

theorem installed_no_book {N n m Q r : ℕ} (P : FieldSlot m → Proposal N n) (seed : T)
    (probeBits : List Bool) (publicState : Store Compact.Stack Cell) (middle count : List Cell)
    (w : Window) (rows : List T) :
    let s := installed (Q := Q) (r := r) P seed none probeBits rows publicState middle count
    ∃ price, block.Exec (bank s [] [] (tape w.tree) []) (bank s (tape .nil) [] [] []) price := by
  intro s
  let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
  let book := Wave3GCompactProbeMount.encoded P none
  let decoded := FieldArchiveDecodeCm.listTree (rows.reverse.map fun y => .pair y .nil)
  have bad : ¬CompactSourceArchivePlanCm.usable book := by
    intro good
    exact good.2.2 rfl
  have reject := CompactSourceArchivePlanCm.missing_book w header book decoded bad
  exact ⟨_, valid_archive s w header book (rows.reverse.map fun y => .pair y .nil)
    (archive_exact P seed none probeBits rows publicState middle count) rfl rfl reject⟩

theorem installed_exhausted {N n m Q r cap : ℕ} (P : FieldSlot m → Proposal N n) (seed : T)
    (book : LateUniformProbeFamily.Tuple P) (probeBits : List Bool)
    (publicState : Store Compact.Stack Cell) (middle count : List Cell)
    (w : Window) {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (empty : AcceptedFieldArchiveCm.accepted outs.reverse = []) :
    let s := installed (Q := Q) (r := r) P seed (some book) probeBits rows publicState middle count
    ∃ price, block.Exec (bank s [] [] (tape w.tree) []) (bank s (tape .nil) [] [] []) price := by
  intro s
  let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
  let encoded := Wave3GCompactProbeMount.encoded P (some book)
  have valid : CompactSourceArchivePlanCm.usable encoded := by
    refine ⟨rfl, rfl, ?_⟩
    intro h
    change T.pair BitTape.Probe.Cache.choose _ = .nil at h
    cases h
  have reject := CompactSourceArchivePlanCm.exhausted w header encoded valid (reverse_rows rowMatch)
    (by simpa only [List.length_reverse] using size) empty
  exact ⟨_, valid_archive s w header encoded (rows.reverse.map fun y => .pair y .nil)
    (archive_exact P seed (some book) probeBits rows publicState middle count) rfl rfl reject⟩

end CompactSourcePlanCm

#print axioms CompactSourcePlanCm.valid_archive
#print axioms CompactSourcePlanCm.malformed_archive
#print axioms CompactSourcePlanCm.installed_ready
#print axioms CompactSourcePlanCm.installed_no_book
#print axioms CompactSourcePlanCm.installed_exhausted
