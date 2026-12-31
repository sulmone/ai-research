/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RadixCompletionRecoveryCm
public import ExpandedRecoveryCm
public import ExpandedSignedLedgerAppendCm
public import PrivateCompletionMaskBridgeCm
public import Batteries.Tactic.OpenPrivate
public import ChronologicalRecoveryCm
import all ChronologicalRecoveryCm
public import CompletedChronologicalRecoveryCm
import all CompletedChronologicalRecoveryCm
public import ReachedRecoverStageCm
import all PrivateRadixCompletionCm
import all RadixCompletionRecoveryCm
import all CompactFactorReturnCm

public section

/-! Consume the measured clean private count and the reached expanded
relation ledger at a shared sparse-recovery entry. -/
noncomputable section
namespace ExpandedRadixRecoveryCm

open BitTape BitTape.Packing BitXCode
open scoped Classical
open PrivateRadixQueriesCm (Cap PrivateRow)
open PrivateCompletionMaskCm (Certificate)
open RadixCompletionRecoveryCm (entries capLedger capQuota maskResult)
open ExpandedLedgerSurveyCm (Record)
open private port from ChronologicalRecoveryCm
open private empty_exec from CompletedChronologicalRecoveryCm
open ReachedRecoverStageCm (factorPort statusPort)

set_option maxHeartbeats 1300000
set_option maxRecDepth 29000

abbrev Mask := InstalledPrivateRadixMaskCm.Tape
abbrev Gate := CompletedPrivateQuotaGateCm.Tape
abbrev Recovery := ExpandedRecoveryCm.Tape
abbrev Tape := Mask ⊕ (Recovery ⊕ (Gate ⊕ Unit))

def retainedPort : Recovery := .inl (port (.inr false))
def framePort : Recovery := .inl (port (.inl (.inl (.inl (some .forward)))))
@[expose] def publicSlot (i : Compact.Stack) : Tape := .inr (.inl (.inl (.inl i)))
@[expose] def reverseAt : Tape := .inr (.inr (.inr ()))

def gatePort : Gate → Tape
  | .inl .resident => .inl capLedger
  | .inl .completion => .inl maskResult
  | .inl .count => .inr (.inl retainedPort)
  | .inr false => .inl capQuota
  | i => .inr (.inr (.inl i))

theorem gatePort_inj : Function.Injective gatePort := by
  rintro (i|i) (j|j) h <;> cases i <;> cases j <;> first | rfl | cases h

@[expose] def injection {I J : Type} (f : I → J) (injective : Function.Injective f) : Link I J where
  toSlot i := some (f i)
  fromSlot j := if h : ∃ i, f i = j then some (Classical.choose h) else none
  forward := by
    intro i j h
    cases h
    have found : ∃ k, f k = f i := ⟨i, rfl⟩
    rw [dite_eq_left found, Option.some.injEq]
    exact injective (Classical.choose_spec found)
  backward := by
    intro j i h
    by_cases found : ∃ k, f k = j
    · rw [dite_eq_left found] at h
      exact congrArg some (Option.some.inj h ▸ Classical.choose_spec found)
    · simp [found] at h

@[expose] def overlay {I J : Type} (l : Link I J) (s : Store J Cell) (t : Store I Cell) :
    Store J Cell := fun j => match l.fromSlot j with | some i => t i | none => s j

theorem overlay_at {I J : Type} (l : Link I J) (s : Store J Cell) (t : Store I Cell)
    {i : I} {j : J} (slot : l.toSlot i = some j) : overlay l s t j = t i := by
  simp only [overlay, l.forward i j slot]

theorem overlay_off {I J : Type} (l : Link I J) (s : Store J Cell) (t : Store I Cell)
    {j : J} (off : l.fromSlot j = none) : overlay l s t j = s j := by simp only [overlay, off]

theorem sub {I J : Type} [Fintype I] (l : Link I J) (f : I → J)
    (slot : ∀ i, l.toSlot i = some (f i)) {B : Block I} {s t : Store I Cell}
    {m : Store J Cell} {work : ℕ} (ran : B.Exec s t work)
    (input : ∀ i, s i = m (f i)) :
    (l.subcall B).Exec m (overlay l m t) work := by
  exact l.subrun ran (fun i => by simpa only [Link.get, slot i] using input i)
    (fun i => by simpa only [Link.get, slot i] using (overlay_at l m t (slot i)).symm)
    (fun j e => (overlay_off l m t e).symm)

theorem drawSub {I J : Type} [Fintype I] (l : Link I J) (f : I → J)
    (slot : ∀ i, l.toSlot i = some (f i)) {B : Draw.Block I} {s t : Store I Cell}
    {m : Store J Cell} {bits : List Bool} {work : ℕ} (ran : B.Exec s t bits work)
    (input : ∀ i, s i = m (f i)) :
    (l.drawSub B).Exec m (overlay l m t) bits work := by
  exact l.drawRun ran (fun i => by simpa only [Link.get, slot i] using input i)
    (fun i => by simpa only [Link.get, slot i] using (overlay_at l m t (slot i)).symm)
    (fun j e => (overlay_off l m t e).symm)

@[expose] def maskLink : Link Mask Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|_) i h
    all_goals cases h
    rfl

def gateLink := injection gatePort gatePort_inj

@[expose] def recoveryLink : Link Recovery Tape where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|(_|_)) i h
    all_goals cases h
    rfl

private def orientPort : Bool → Tape
  | false => reverseAt
  | true => .inr (.inl framePort)

def orientLink := injection orientPort (by intro i j h; cases i <;> cases j <;> first | rfl | cases h)

private def compactLink : Link ReachedRecoverStageCm.Tape Tape where
  toSlot i := some (.inr (.inl (.inl i)))
  fromSlot | .inr (.inl (.inl i)) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|((_|_)|_)) i h <;> cases h
    rfl

@[expose] def bank (m : Store Mask Cell) (g : Store Gate Cell) (r : Store Recovery Cell)
    (expanded : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr (.inl i) => r i
  | .inr (.inr (.inl i)) => g i
  | .inr (.inr (.inr _)) => expanded

def readyAt : Tape := gatePort CompletedPrivateQuotaGateCm.ready
def ready (v : View Tape Cell) := v readyAt == some (.bit true)

def prepare :=
  (maskLink.subcall InstalledPrivateRadixMaskCm.block).draw.seq
    (gateLink.drawSub CompletedPrivateQuotaGateCm.block)

def orient := orientLink.subcall PrivateRowChronologyCm.flush
def active := orient.draw.seq (recoveryLink.drawSub ExpandedRecoveryCm.block)
def reject := (compactLink.subcall CompletedChronologicalRecoveryCm.emptyReturn).draw
def dispatch := Draw.Block.choose ready active reject
def block := prepare.seq dispatch

@[expose] def reverseFrames (rs : List Record) := (ExpandedSignedLedgerAppendCm.stream rs).reverse

@[expose] def initialRecovery (c : Store Compact.Stack Cell) (p : Store ExpandedRecoveryCm.Pub Cell)
    (f : Store ExpandedRecoveryCm.Itinerary Cell) : Store Recovery Cell :=
  let s := ExpandedSparseCm.start [] 0
  ExpandedRecoveryCm.store s (ExpandedRecoveryCm.recoveryInput s c p f)

@[expose] def start (m : Store Cap Cell) (w : ℕ) (certs : List Certificate) (frames : List Cell)
    (c : Store Compact.Stack Cell) (p : Store ExpandedRecoveryCm.Pub Cell)
    (f : Store ExpandedRecoveryCm.Itinerary Cell) :=
  bank (InstalledPrivateRadixMaskCm.input m w certs)
    (CompletedPrivateQuotaGateCm.bank (CompletedPrivatePrefixCm.bank [] [] [] 0) [] [])
    (initialRecovery c p f) frames

@[expose] def counted (rs : List PrivateRow) (certs : List Certificate) :=
  CompletedPrivatePrefixCm.retained (entries rs certs)

structure OrderedLedger (privateRows : List TenScreenPrivateParityCm.Row)
    (publicRows : List CorrectedPrivateSurveyCm.Public) where
  privateFrames : List Record
  publicFrames : List Record
  privateOrigin : T → T
  privateOrder : privateFrames.map (fun r => privateOrigin r.expanded.original) =
    privateRows.map (·.original)
  publicOrder : publicFrames.map (·.expanded.original) =
    publicRows.map (fun r => CorrectedPrivateSurveyCm.input (.inr r))
  marked : ∀ r ∈ privateFrames, r.expanded.retained = true
  unmarked : ∀ r ∈ publicFrames, r.expanded.retained = false

@[expose] def OrderedLedger.frames {ps qs} (order : OrderedLedger ps qs) :=
  order.privateFrames ++ order.publicFrames

theorem OrderedLedger.prefix_length {ps qs} (order : OrderedLedger ps qs) :
    order.privateFrames.length = ps.length := by
  simpa only [List.length_map] using congrArg List.length order.privateOrder

theorem OrderedLedger.fit {ps qs} (order : OrderedLedger ps qs) :
    ps.length ≤ (ExpandedLedgerSurveyCm.rows order.frames).length := by
  rw [← order.prefix_length]
  simp [ExpandedLedgerSurveyCm.rows, OrderedLedger.frames]

theorem OrderedLedger.marker {ps qs} (order : OrderedLedger ps qs) :
    (ExpandedLedgerSurveyCm.rows order.frames).map (fun row => decide (0 ∈ row)) =
      List.replicate ps.length true ++ List.replicate qs.length false := by
  have marker (r : Record) : decide (0 ∈ ExpandedLedgerSurveyCm.row r) = r.expanded.retained := by
    cases e : r.expanded.retained
    · exact decide_eq_false (fun h => by simpa only [e, Bool.false_eq_true] using
        (ExpandedRelationParityCm.marker r.expanded).mp h)
    · exact decide_eq_true ((ExpandedRelationParityCm.marker r.expanded).mpr e)
  have a : order.privateFrames.map (·.expanded.retained) = List.replicate ps.length true := by
    rw [← order.prefix_length, ← List.map_const]
    exact List.map_congr_left order.marked
  have len : order.publicFrames.length = qs.length := by
    simpa only [List.length_map] using congrArg List.length order.publicOrder
  have b : order.publicFrames.map (·.expanded.retained) = List.replicate qs.length false := by
    rw [← len, ← List.map_const]
    exact List.map_congr_left order.unmarked
  simp only [ExpandedLedgerSurveyCm.rows, List.map_map, Function.comp_def, marker,
    OrderedLedger.frames, List.map_append]
  rw [a, b]

theorem injection_off {I J : Type} (f : I → J) (inj : Function.Injective f) {j : J}
    (apart : ∀ i, f i ≠ j) : (injection f inj).fromSlot j = none := by
  have absent : ¬ ∃ i, f i = j := fun ⟨i, same⟩ => apart i same
  simp [injection, absent]

@[expose] def gateResult (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) : Store Gate Cell :=
  CompletedPrivateQuotaGateCm.bank (CompletedPrivatePrefixCm.output (entries ps certs))
    [] (Compact.bin (decide (q ≤ (counted ps certs).length)).toNat)

def prepared (s : Store Tape Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) :=
  overlay gateLink (overlay maskLink s done) (gateResult ps certs q)

@[expose] def gateWork (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) :=
  CompletedPrivatePrefixCm.price (entries ps certs) + 1 +
    CompletedPrivateQuotaGateCm.price (counted ps certs).length q

theorem prepare_exec (m : Store Cap Cell) (ps : List PrivateRow) (certs : List Certificate)
    (w last q : ℕ) (ledger : List Cell) (c : Store Compact.Stack Cell)
    (p : Store ExpandedRecoveryCm.Pub Cell) (f : Store ExpandedRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (ps.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    {work : ℕ}
    (masked : InstalledPrivateRadixMaskCm.block.Exec (InstalledPrivateRadixMaskCm.input m w certs)
      (InstalledPrivateRadixMaskCm.output m w last certs ps) work)
    (maskExact : InstalledPrivateRadixMaskCm.output m w last certs ps maskResult =
      CompletedPrivatePrefixCm.decisionBits (entries ps certs)) :
    let input := start m w certs ledger c p f
    let done := InstalledPrivateRadixMaskCm.output m w last certs ps
    prepare.Exec input (prepared input done ps certs q) [] (work+1+gateWork ps certs q) := by
  intro input done
  have ran := sub maskLink Sum.inl (fun _ => rfl) (m := input) masked (fun _ => rfl)
  have quota := CompletedPrivateQuotaGateCm.exec (entries ps certs) q
  have gate := drawSub gateLink gatePort (fun _ => rfl)
    (m := overlay maskLink input done) quota (by
      rintro (i|i)
      · cases i with
        | resident =>
          change (ChronologicalPrivateSlotCm.privateStream (CompletedPrivatePrefixCm.allRows
            (entries ps certs))).reverse = m (.inl PrivateArchiveCapMountCm.ledger)
          rw [RadixCompletionRecoveryCm.entry_rows, archive]
          congr 1
          simp only [ChronologicalPrivateSlotCm.privateStream, PrivateArchiveCapCm.stream,
            PrivateArchiveCapCm.encode, batch, List.flatMap_map]
        | completion => exact maskExact.symm
        | archive | count | carry => rfl
      · cases i
        · exact minimum.symm
        · rfl)
  exact ran.draw.seq gate

theorem prepared_ready (s : Store Tape Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) :
    ready (peek (prepared s done ps certs q)) = decide (q ≤ (counted ps certs).length) := by
  have slot := overlay_at gateLink (overlay maskLink s done) (gateResult ps certs q)
    (i := CompletedPrivateQuotaGateCm.ready) rfl
  change ((prepared s done ps certs q readyAt).head? == some (.bit true)) = _
  change ((overlay gateLink (overlay maskLink s done) (gateResult ps certs q)
    (gatePort CompletedPrivateQuotaGateCm.ready)).head? == some (.bit true)) = _
  rw [slot]
  exact CompletedPrivateQuotaGateCm.gate_value _ q (counted ps certs).length

theorem prepared_count (s : Store Tape Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) :
    prepared s done ps certs q (.inr (.inl retainedPort)) =
      Compact.bin (counted ps certs).length :=
  overlay_at gateLink (overlay maskLink s done) (gateResult ps certs q)
    (i := .inl .count) rfl

theorem prepared_private (s : Store Tape Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) :
    prepared s done ps certs q (.inl capLedger) =
      (ChronologicalPrivateSlotCm.privateStream (counted ps certs)).reverse :=
  overlay_at gateLink (overlay maskLink s done) (gateResult ps certs q)
    (i := .inl .resident) rfl

theorem prepared_untouched (s : Store Tape Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) {j : Recovery}
    (off : j ≠ retainedPort) :
    prepared s done ps certs q (.inr (.inl j)) = s (.inr (.inl j)) := by
  have apart : ∀ i, gatePort i ≠ .inr (.inl j) := by
    rintro (i|i) h <;> cases i <;> cases h
    exact off rfl
  have missing : gateLink.fromSlot (.inr (.inl j)) = none := injection_off _ _ apart
  rw [prepared, overlay_off _ _ _ missing]
  rfl

theorem prepared_reverse (s : Store Tape Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q : ℕ) :
    prepared s done ps certs q reverseAt = s reverseAt := by
  have apart : ∀ i, gatePort i ≠ reverseAt := by
    rintro (i|i) h <;> cases i <;> cases h
  have missing : gateLink.fromSlot reverseAt = none := injection_off _ _ apart
  rw [prepared, overlay_off _ _ _ missing]
  rfl

@[expose] def liveRecovery (rs : List Record) (n : ℕ) (c : Store Compact.Stack Cell)
    (p : Store ExpandedRecoveryCm.Pub Cell) (f : Store ExpandedRecoveryCm.Itinerary Cell) :=
  let s := ExpandedSparseCm.start rs n
  ExpandedRecoveryCm.store s (ExpandedRecoveryCm.recoveryInput s c p f)

theorem live_other (rs : List Record) (n : ℕ) (c : Store Compact.Stack Cell)
    (p : Store ExpandedRecoveryCm.Pub Cell) (f : Store ExpandedRecoveryCm.Itinerary Cell)
    {i : Recovery} (notCount : i ≠ retainedPort) (notFrame : i ≠ framePort) :
    liveRecovery rs n c p f i = initialRecovery c p f i := by
  rcases i with (i|i)
  · rcases i with (_|(((b|_)|_)|_))
    all_goals try rfl
    rcases b with ((a|_)|flag)
    · rcases a with (selected|_)
      · cases selected with
        | none => rfl
        | some v => cases v <;> first | rfl | exact (notFrame rfl).elim
      · rfl
    · rfl
    · cases flag <;> first | rfl | exact (notCount rfl).elim
  · cases i <;> rfl

def oriented (s : Store Tape Cell) (rs : List Record) :=
  overlay orientLink s (PrivateRowChronologyCm.bank [] (ExpandedSignedLedgerAppendCm.stream rs))

theorem orient_exec {s : Store Tape Cell} (rs : List Record)
    (actual : s reverseAt = reverseFrames rs) (blank : s (.inr (.inl framePort)) = []) :
    orient.Exec s (oriented s rs) ((ExpandedSignedLedgerAppendCm.stream rs).length + 1) := by
  have turn := sub orientLink orientPort (fun _ => rfl) (m := s)
    (PrivateRowChronologyCm.flush_exec (ExpandedSignedLedgerAppendCm.stream rs) [])
    (by intro b; cases b; exact actual.symm; exact blank.symm)
  simpa only [orient, oriented, List.append_nil] using turn

theorem live_input (m : Store Cap Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q w : ℕ) (rs : List Record)
    (c : Store Compact.Stack Cell) (p : Store ExpandedRecoveryCm.Pub Cell)
    (f : Store ExpandedRecoveryCm.Itinerary Cell) (i : Recovery) :
    liveRecovery rs (counted ps certs).length c p f i =
      oriented (prepared (start m w certs (reverseFrames rs) c p f) done ps certs q) rs
        (.inr (.inl i)) := by
  by_cases equal : i = framePort
  · subst i
    exact (overlay_at orientLink
      (prepared (start m w certs (reverseFrames rs) c p f) done ps certs q)
      (PrivateRowChronologyCm.bank [] (ExpandedSignedLedgerAppendCm.stream rs))
      (i := true) rfl).symm
  · have apart : ∀ b, orientPort b ≠ .inr (.inl i) := by
      intro b h
      cases b <;> cases h
      exact equal rfl
    have missing : orientLink.fromSlot (.inr (.inl i)) = none := injection_off _ _ apart
    unfold oriented
    rw [overlay_off _ _ _ missing]
    by_cases same : i = retainedPort
    · subst i
      exact (prepared_count _ _ _ _ _).symm
    · rw [prepared_untouched _ _ _ _ _ same]
      exact live_other rs _ c p f same equal

theorem active_exec (m : Store Cap Cell) (done : Store Mask Cell)
    (ps : List PrivateRow) (certs : List Certificate) (q w : ℕ) (rs : List Record)
    (c : Store Compact.Stack Cell) (p : Store ExpandedRecoveryCm.Pub Cell)
    (f : Store ExpandedRecoveryCm.Itinerary Cell)
    {out : Store Recovery Cell} {bits : List Bool} {work : ℕ}
    (ran : ExpandedRecoveryCm.block.Exec (liveRecovery rs (counted ps certs).length c p f)
      out bits work) :
    let s := prepared (start m w certs (reverseFrames rs) c p f) done ps certs q
    active.Exec s (overlay recoveryLink (oriented s rs) out) bits
      ((ExpandedSignedLedgerAppendCm.stream rs).length+1+1+work) := by
  intro s
  have turn := orient_exec rs (s := s) (prepared_reverse _ _ _ _ _)
    (by
      dsimp only [s]
      rw [prepared_untouched _ _ _ _ _ (j := framePort) (by nofun)]
      rfl)
  have recover := drawSub recoveryLink (fun i => .inr (.inl i)) (fun _ => rfl) ran
    (live_input m done ps certs q w rs c p f)
  exact turn.draw.seq recover

theorem with_mask (m : Store Cap Cell) (ps : List PrivateRow) (certs : List Certificate)
    (w last q : ℕ) {qs : List CorrectedPrivateSurveyCm.Public}
    (order : OrderedLedger (counted ps certs) qs)
    (c : Store Compact.Stack Cell) (p : Store ExpandedRecoveryCm.Pub Cell)
    (f : Store ExpandedRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (ps.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    {maskWork : ℕ}
    (masked : InstalledPrivateRadixMaskCm.block.Exec (InstalledPrivateRadixMaskCm.input m w certs)
      (InstalledPrivateRadixMaskCm.output m w last certs ps) maskWork)
    (maskExact : InstalledPrivateRadixMaskCm.output m w last certs ps maskResult =
      CompletedPrivatePrefixCm.decisionBits (entries ps certs))
    (enough : q ≤ (counted ps certs).length)
    {out : Store Recovery Cell} {bits : List Bool} {work : ℕ}
    (ran : ExpandedRecoveryCm.block.Exec (liveRecovery order.frames (counted ps certs).length c p f)
      out bits work) :
    let input := start m w certs (reverseFrames order.frames) c p f
    let prep := prepared input (InstalledPrivateRadixMaskCm.output m w last certs ps) ps certs q
    let final := overlay recoveryLink (oriented prep order.frames) out
    block.Exec input final bits (maskWork+1+gateWork ps certs q+1+
      ((ExpandedSignedLedgerAppendCm.stream order.frames).length+1+1+work+2)) ∧
    ∀ i, final (publicSlot i) = out (.inl (.inl i)) := by
  intro input prep final
  have before := prepare_exec m ps certs w last q (reverseFrames order.frames) c p f
    archive minimum masked maskExact
  have after := active_exec m (InstalledPrivateRadixMaskCm.output m w last certs ps)
    ps certs q w order.frames c p f ran
  have passed : ready (peek prep) = true := by rw [prepared_ready, decide_eq_true enough]
  have chosen := Draw.Block.choose_yes (P := active) (D := reject) (cond := ready) passed after
  exact ⟨before.seq chosen, fun _ => rfl⟩

theorem quota_rejected (m : Store Cap Cell) (ps : List PrivateRow) (certs : List Certificate)
    (w last q N : ℕ) (frames : List Cell) (scratch : ReachedRecoverStageCm.Scratch)
    (p : Store ExpandedRecoveryCm.Pub Cell) (f : Store ExpandedRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (ps.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    {maskWork : ℕ}
    (masked : InstalledPrivateRadixMaskCm.block.Exec (InstalledPrivateRadixMaskCm.input m w certs)
      (InstalledPrivateRadixMaskCm.output m w last certs ps) maskWork)
    (maskExact : InstalledPrivateRadixMaskCm.output m w last certs ps maskResult =
      CompletedPrivatePrefixCm.decisionBits (entries ps certs))
    (short : (counted ps certs).length < q)
    (noFactor : f factorPort = []) (noStatus : f statusPort = []) :
    let input := start m w certs frames (ReachedRecoverStageCm.initial N scratch) p f
    ∃ final, block.Exec input final [] (maskWork+1+gateWork ps certs q+1+
      (CompletedChronologicalRecoveryCm.emptyPrice N scratch+2)) ∧
    (∀ i, final (publicSlot i) = Compact.output N none i) ∧ final reverseAt = frames := by
  intro input
  let c := ReachedRecoverStageCm.initial N scratch
  let done := InstalledPrivateRadixMaskCm.output m w last certs ps
  let prep := prepared input done ps certs q
  let livePub : Store ExpandedRecoveryCm.Pub Cell :=
    fun i => prep (.inr (.inl (.inl (.inr (.inl i)))))
  have ran := empty_exec N scratch livePub f noFactor noStatus
  have gone := sub compactLink (fun i => .inr (.inl (.inl i))) (fun _ => rfl) (m := prep) ran (by
    rintro (i|(i|i))
    · change c i = prepared input done ps certs q (.inr (.inl (.inl (.inl i))))
      rw [prepared_untouched _ _ _ _ _ (by nofun)]
      rfl
    · rfl
    · change f i = prepared input done ps certs q (.inr (.inl (.inl (.inr (.inr i)))))
      rw [prepared_untouched _ _ _ _ _ (by nofun)]
      rfl)
  have fails : ready (peek prep) = false := by
    dsimp only [prep]
    rw [prepared_ready, decide_eq_false (Nat.not_le_of_lt short)]
  have rejected := Draw.Block.choose_no (P := active) (D := reject) (cond := ready) fails gone.draw
  have first := prepare_exec m ps certs w last q frames c p f archive minimum masked maskExact
  refine ⟨_, first.seq rejected, ?_, ?_⟩
  · intro i
    rw [show publicSlot i = .inr (.inl (.inl (.inl i))) from rfl]
    exact (overlay_at compactLink _ _ (i := .inl i) rfl).trans
      (ReachedRecoverStageCm.done_public N none livePub _ i)
  · exact (overlay_off compactLink _ _ (j := reverseAt) rfl).trans (prepared_reverse _ _ _ _ _)

end ExpandedRadixRecoveryCm

#print axioms ExpandedRadixRecoveryCm.prepare_exec
#print axioms ExpandedRadixRecoveryCm.OrderedLedger.marker
#print axioms ExpandedRadixRecoveryCm.with_mask
#print axioms ExpandedRadixRecoveryCm.quota_rejected
