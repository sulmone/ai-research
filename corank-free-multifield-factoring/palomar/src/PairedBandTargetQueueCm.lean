/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedTargetReceiptCm
public import LaterBandTargetLatchCm
import all PairedTargetReceiptCm
public import CorrectedBandTargetQueueCm
import all CorrectedBandTargetQueueCm
public import PairedPublicTargetCm
import all PairedPublicTargetCm

public section

/-! Run the ordered targets with paired archive receipts. The first
band keeps erasure semantics, while later bands mark exhaustion before
the target cleanup clears the retained flag. -/
noncomputable section
namespace PairedBandTargetQueueCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedArchiveFrameCm (Request request)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CompactIndexedSourceScanCm (records)
open CorrectedBandTargetQueueCm (input load load_run returned lapFee store queue)
open LaterBandTargetLatchCm (latch missed)
open private reset reset_run live status from CorrectedBandTargetQueueCm
open private scanLink from PairedPublicTargetCm
open private localLink drawPair savePair appendBoth present idle from PairedTargetReceiptCm

set_option maxHeartbeats 4000000
set_option maxRecDepth 34000

abbrev Tag := PairedTargetReceiptCm.Tag
abbrev Local := CorrectedBandTargetQueueCm.Port
abbrev Port := Local ⊕ (Unit ⊕ (Unit ⊕ Unit))

@[expose] def bank (m : Store Local Cell) (spare certs failed : List Cell) : Store Port Cell
  | .inl i => m i
  | .inr (.inl ()) => spare
  | .inr (.inr (.inl ())) => certs
  | .inr (.inr (.inr ())) => failed

@[expose] def certPort : Port := .inr (.inr (.inl ()))
@[expose] def failure : Port := .inr (.inr (.inr ()))

@[expose] def frames (tags : List Tag) :=
  PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records tags)

theorem frames_append (a b : List Tag) : frames (a ++ b) = frames a ++ frames b := by
  simp [frames, PrivateCompletionDictionaryCm.frames, PrivateCompletionDictionaryCm.records, batch, List.flatMap_append]

private def targetLink : Link Local Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def pairLink : Link PairedTargetReceiptCm.Port Port where
  toSlot
    | .inl (.inl i) => some (.inl (.inl i))
    | .inl (.inr ()) => some (.inr (.inl ()))
    | .inr () => some certPort
  fromSlot
    | .inl (.inl i) => some (.inl (.inl i))
    | .inr (.inl ()) => some (.inl (.inr ()))
    | .inr (.inr (.inl ())) => some (.inr ())
    | _ => none
  forward := by
    rintro ((_ | u) | v) j h
    · cases h; rfl
    · cases u; cases h; rfl
    · cases v; cases h; rfl
  backward := by
    rintro ((_ | _) | (u | (v | e))) i h
    · cases h; rfl
    · cases h
    · cases u; cases h; rfl
    · cases v; cases h; rfl
    · cases e; cases h

private def stampStep (later : Bool) (v : View Port Cell) : Port → Cmd Cell
  | .inr (.inr (.inr ())) =>
    if later && (v (.inl status)).isNone && (v failure).isNone then .push .mark else .stay
  | _ => .stay

private def stamp (later : Bool) := Order.Control.one (stampStep later)

def lap (later : Bool) := (((targetLink.subcall load).draw.seq
  (pairLink.drawSub PairedTargetReceiptCm.block)).seq (stamp later).draw).seq
  (targetLink.subcall reset).draw

def block (later : Bool) := (lap later).again (.inl live)

private theorem mark_read (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is rest : List ℕ) (new certs : List Cell) (later bad retained : Bool) :
    let seen := store (returned s w rest new retained) (queue ws) (records is) [.mark]
    (stamp later).Exec (bank seen [] certs (latch bad))
      (bank seen [] certs (latch (bad || (later && !retained)))) 1 := by
  intro seen
  apply Order.Control.exec
  rintro (_ | (u | (v | k)))
  · rfl
  · cases u; rfl
  · cases v; rfl
  · cases k; cases later <;> cases bad <;> cases retained <;> rfl

private theorem lap_run (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is rest : List ℕ) (old new certs nextCerts : List Cell) (later bad retained : Bool)
    {coins : List Bool} {work : ℕ}
    (ran : PairedTargetReceiptCm.block.Exec
      (PairedTargetReceiptCm.bank (PairedPublicTargetCm.bank
        (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old) []) certs)
      (PairedTargetReceiptCm.bank (PairedPublicTargetCm.bank (returned s w rest new retained) []) nextCerts)
        coins work) :
    (lap later).Exec (bank (input s is (w :: ws) old) [] certs (latch bad))
      (bank (input s is ws new) [] nextCerts (latch (bad || (later && !retained))))
      coins (lapFee w is rest retained work + 2) := by
  let start := store (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old)
    (queue ws) (records is) [.mark]
  let seen := store (returned s w rest new retained) (queue ws) (records is) [.mark]
  have a := targetLink.subrun (load_run s old w ws is)
    (m := bank (input s is (w :: ws) old) [] certs (latch bad))
    (s := bank start [] certs (latch bad)) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (u | (v | k))) h
      · cases h
      · cases u; rfl
      · cases v; rfl
      · cases k; rfl)
  have b := pairLink.drawRun ran (m := bank start [] certs (latch bad))
    (s := bank seen [] nextCerts (latch bad))
    (by rintro ((_ | u) | v); rfl; cases u; rfl; cases v; rfl)
    (by rintro ((_ | u) | v); rfl; cases u; rfl; cases v; rfl) (by
      rintro ((_ | e) | (u | (v | k))) h
      · cases h
      · cases e <;> rfl
      · cases u; cases h
      · cases v; cases h
      · cases k; rfl)
  have c := mark_read s w ws is rest new nextCerts later bad retained
  have d := targetLink.subrun (reset_run s w ws is rest new retained)
    (m := bank seen [] nextCerts (latch (bad || (later && !retained))))
    (s := bank (input s is ws new) [] nextCerts (latch (bad || (later && !retained))))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (u | (v | k))) h
      · cases h
      · cases u; rfl
      · cases v; rfl
      · cases k; rfl)
  have paid : lapFee w is rest retained work + 2 =
      CorrectedBandTargetQueueCm.loadFee w is + 1 + work + 1 + 1 + 1 + CorrectedBandTargetQueueCm.resetFee w rest retained := by
    unfold lapFee
    omega
  rw [paid]
  simpa only [lap, List.nil_append, List.append_nil] using (((a.draw.seq b).seq c.draw).seq d.draw)

private theorem exhausted (s : Store FreshSetupEntryCm.Tape Cell) (w : Window)
    (ledger certs : List Cell) {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (ran : CompactIndexedSourceScanCm.Reached PairedIndexedShellCm.attempt s w indices scanned rest [] coins work) :
    PairedTargetReceiptCm.block.Exec
      (PairedTargetReceiptCm.bank (PairedPublicTargetCm.bank
        (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w indices) ledger) []) certs)
      (PairedTargetReceiptCm.bank (PairedPublicTargetCm.bank
        (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.final s w rest []) ledger) []) certs)
      coins (work + 1 + 1 + (1 + 2)) := by
  let start := PairedPublicTargetCm.bank (CorrectedIndexedPublicScanCm.bank
    (CompactIndexedSourceScanCm.input s w indices) ledger) []
  let out := PairedPublicTargetCm.bank (CorrectedIndexedPublicScanCm.bank
    (CompactIndexedSourceScanCm.final s w rest []) ledger) []
  obtain ⟨_, scanned⟩ := CompactIndexedSourceScanCm.ran ran
  have found := scanLink.drawRun scanned (m := start) (s := out) (fun _ => rfl) (fun _ => rfl)
    (by rintro ((_ | u) | v) h; cases h; cases u; rfl; cases v; rfl)
  have a := localLink.drawRun found (m := PairedTargetReceiptCm.bank start certs)
    (s := PairedTargetReceiptCm.bank out certs) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | u) h; cases h; cases u; rfl)
  have no : idle.Exec (PairedTargetReceiptCm.bank out certs) (PairedTargetReceiptCm.bank out certs) [] 1 := by
    apply Block.Exec.draw
    apply Order.Control.exec
    intro i
    rfl
  have b := Draw.Block.choose_no (P := (savePair.seq appendBoth).draw)
    (show present (peek (PairedTargetReceiptCm.bank out certs)) = false from rfl) no
  simpa only [PairedTargetReceiptCm.block, drawPair, PairedIndexedShellCm.block, List.append_nil, start, out]
    using a.seq b

inductive Completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ) (old : List Public) :
    List Public → List ℕ → Bool → List Tag → List Bool → ℕ → Prop
  | hit (src bulk : Request) (unread : T) (q : src.archive.parent = w.prime)
      (shell : BandShellRequestsCm.Request) (same : shell.archive = src.archive) (matchKey : PairedBandShellCm.Match shell bulk.archive)
      (srcBound bulkBound : ℕ)
      (srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src), (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound)
      (bulkFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request bulk), (Wave3GCRTParityLabels.code pe.1).size ≤ bulkBound)
      (sourceBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook src))
      (bulkBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook bulk))
      {scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (ran : CompactIndexedSourceScanCm.Reached PairedIndexedShellCm.attempt s w is scanned rest
        (tape (PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread)) coins work) :
      Completed s w is old (old ++ [.archive (request src) srcBound srcFit, .archive (request bulk) bulkBound bulkFit])
        rest true
        [⟨src.archive.parent, .pair src.archive.tree bulk.archive.tree,
          PairedTargetReceiptCm.ReachedPair.hit s w src bulk unread q shell same matchKey ran⟩] coins
        (work + 1 + 1 + (PairedBandKeyCm.fee src bulk unread + 1 + PairedBandLedgerCm.fee s src bulk unread + 2))
  | exhausted {scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (ran : CompactIndexedSourceScanCm.Reached PairedIndexedShellCm.attempt s w is scanned rest [] coins work) :
      Completed s w is old old rest false [] coins (work + 1 + 1 + (1 + 2))

theorem completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is : List ℕ) (old : List Public) (certs : List Cell) (later bad : Bool)
    {new : List Public} {rest : List ℕ} {retained : Bool} {tags : List Tag} {coins : List Bool} {work : ℕ}
    (done : Completed s w is old new rest retained tags coins work) :
    (lap later).Exec (bank (input s is (w :: ws) (stream old).reverse) [] certs (latch bad))
      (bank (input s is ws (stream new).reverse) [] ((frames tags).reverse ++ certs)
        (latch (bad || (later && !retained)))) coins (lapFee w is rest retained work + 2) := by
  apply lap_run
  cases done with
  | hit src bulk unread q shell same matchKey srcBound bulkBound srcFit bulkFit sourceBook bulkBook ran =>
    obtain ⟨tag, _, equal, paired⟩ := PairedTargetReceiptCm.reached s w src bulk unread q shell same matchKey
      old srcBound bulkBound srcFit bulkFit sourceBook bulkBook ran certs
    let received : Tag := ⟨src.archive.parent, .pair src.archive.tree bulk.archive.tree,
      PairedTargetReceiptCm.ReachedPair.hit s w src bulk unread q shell same matchKey ran⟩
    have shape : frames [received] = Packing.segment (PrivateCompletionDictionaryCm.record tag.record) := by
      rw [equal]
      change Packing.segment (PrivateCompletionDictionaryCm.record (PairedBandLedgerCm.certificate src bulk)) ++ [] = _
      exact List.append_nil _
    rw [← shape] at paired
    exact paired
  | exhausted ran => exact exhausted s w (stream old).reverse certs ran

inductive Trace (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) :
    Stream → List Window → List Public → List Public → List Bool → List Tag → List Bool → ℕ → Prop
  | done (w : Stream) (old : List Public) : Trace s is w [] old old [] [] [] 0
  | next {w target rest old mid new pending retained used tail report tagged remaining work later}
      (reached : Completed s target is old mid pending retained tagged used work)
      (fair : Draw.Covers w 0 used)
      (following : Trace s is (Fair.drop used.length w) rest mid new report remaining tail later) :
      Trace s is w (target :: rest) old new (retained :: report) (tagged ++ remaining) (used ++ tail)
        (lapFee target is pending retained work + 2 + later)

theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (later bad : Bool)
    {w : Stream} {ws : List Window} {old new : List Public} {report : List Bool} {tags : List Tag}
    {coins : List Bool} {work : ℕ} (trace : Trace s is w ws old new report tags coins work) (certs : List Cell) :
    report.length = ws.length ∧ Draw.Covers w 0 coins ∧
      (block later).Exec (bank (input s is ws (stream old).reverse) [] certs (latch bad))
        (bank (input s is [] (stream new).reverse) [] ((frames tags).reverse ++ certs)
          (latch (bad || (later && missed report)))) coins (work + 2 * ws.length + 1) := by
  suffices h : report.length = ws.length ∧ Draw.Covers w 0 coins ∧
      (lap later).Travel (.inl live) (bank (input s is ws (stream old).reverse) [] certs (latch bad))
        (bank (input s is [] (stream new).reverse) [] ((frames tags).reverse ++ certs)
          (latch (bad || (later && missed report)))) coins (work + 2 * ws.length) by
    exact ⟨h.1, h.2.1, h.2.2.exit rfl⟩
  induction trace generalizing bad certs with
  | done w old =>
    cases bad <;> cases later <;> exact ⟨rfl, trivial, Draw.Runs.refl _ _⟩
  | @next w target rest old mid new pending retained used tail report tagged remaining work more reached fair following ih =>
    have ran := completed s target rest is old certs later bad reached
    have active : bank (input s is (target :: rest) (stream old).reverse) [] certs (latch bad) (.inl live) ≠ [] := by
      change [Cell.mark] ≠ []
      simp
    have head := ran.travel active
    have last := ih (bad || (later && !retained)) ((frames tagged).reverse ++ certs)
    have chronological : Draw.Covers w 0 (used ++ tail) := Draw.covers_append.mpr
      ⟨fair, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp last.2.1⟩
    refine ⟨congrArg Nat.succ last.1, chronological, ?_⟩
    simpa only [frames_append, List.reverse_append, List.append_assoc, missed, Bool.and_or_distrib_left,
      Bool.or_assoc, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using head.trans last.2.2

end PairedBandTargetQueueCm

#print axioms PairedBandTargetQueueCm.completed
#print axioms PairedBandTargetQueueCm.reached
