module

public import InstalledPrivateRadixMaskCm
public import CompletedChronologicalRecoveryCm
public import PublicLedgerRecoveryCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRadixCompletionCm
import all PrivateRadixCompletionCm
public import ReachedRecoverStageCm
public import ChronologicalRecoveryCm
import all ChronologicalRecoveryCm

public section

/-! Transfer the emitted mask directly to completion, using the same
cap ledger and quota cells. Orient the actual public ledger on its
existing sparse input before dispatch. -/
noncomputable section
namespace RadixCompletionRecoveryCm

open BitTape BitTape.Packing
open PrivateRadixQueriesCm (PrivateRow Cap keys primes)
open PrivateCompletionMaskCm (Certificate covered)
open private decoded_mask from PrivateRadixCompletionCm
open ReachedRecoverStageCm (factorPort statusPort)
open private port from ChronologicalRecoveryCm
open scoped Classical

set_option maxRecDepth 35000
set_option maxHeartbeats 950000

abbrev Mask := InstalledPrivateRadixMaskCm.Tape
abbrev Recovery := CompletedChronologicalRecoveryCm.Tape
abbrev Tape := Mask ⊕ (Recovery ⊕ Unit)

private def capPort (i : Cap) : Mask := .inl (.inl (.inl (.inl i)))

def capLedger : Mask := capPort (.inl PrivateArchiveCapMountCm.ledger)
def capQuota : Mask := capPort (.inr .minimum)
@[expose] def maskResult : Mask := InstalledPrivateRadixMaskCm.maskSlot

@[expose] def privateLedger : Recovery := .inr (.inl none)
@[expose] def decisions : Recovery := .inr (.inr .decisions)
@[expose] def quota : Recovery := .inr (.inr .quota)
def publicForward : Recovery := .inl (port PublicLedgerRecoveryCm.forwardAt)
@[expose] def publicSlot (i : Compact.Stack) : Tape := .inr (.inl (CompletedChronologicalRecoveryCm.publicSlot i))

private theorem separateLD : capLedger ≠ maskResult := by nofun
private theorem separateLQ : capLedger ≠ capQuota := by nofun
private theorem separateDQ : maskResult ≠ capQuota := by nofun

@[expose] def bank (m : Store Mask Cell) (s : Store Recovery Cell) (publicTape : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr (.inl i) => if i = privateLedger ∨ i = decisions ∨ i = quota then [] else s i
  | .inr (.inr _) => publicTape

def parked (s : Store Recovery Cell) : Store Recovery Cell :=
  fun i => if i = publicForward then [] else s i

def installed (m : Store Mask Cell) (s : Store Recovery Cell) : Store Mask Cell :=
  fun i => if i = capLedger then s privateLedger else if i = maskResult then s decisions
    else if i = capQuota then s quota else m i

private def recoveryPort (i : Recovery) : Tape :=
  if i = privateLedger then .inl capLedger else if i = decisions then .inl maskResult
  else if i = quota then .inl capQuota else .inr (.inl i)

private def recoveryOwner : Tape → Option Recovery
  | .inl i => if i = capLedger then some privateLedger else if i = maskResult then some decisions
    else if i = capQuota then some quota else none
  | .inr (.inl i) => if i = privateLedger ∨ i = decisions ∨ i = quota then none else some i
  | .inr (.inr _) => none

private def recoveryLink : Link Recovery Tape where
  toSlot i := some (recoveryPort i)
  fromSlot := recoveryOwner
  forward := by
    intro i j known
    have same := Option.some.inj known
    subst j
    by_cases l : i = privateLedger
    · subst i
      simp [recoveryPort, recoveryOwner]
    · by_cases d : i = decisions
      · subst i
        simp [recoveryPort, recoveryOwner, l, Ne.symm separateLD]
      · by_cases q : i = quota
        · subst i
          simp [recoveryPort, recoveryOwner, l, d, Ne.symm separateLQ, Ne.symm separateDQ]
        · simp [recoveryPort, recoveryOwner, l, d, q]
  backward := by
    rintro (j | (j | u)) i h
    · by_cases l : j = capLedger
      · subst j
        simp [recoveryOwner] at h
        subst i
        simp [recoveryPort]
      · by_cases d : j = maskResult
        · subst j
          simp [recoveryOwner,l] at h
          subst i
          rfl
        · by_cases q : j = capQuota
          · subst j
            simp [recoveryOwner,l,d] at h
            subst i
            rfl
          · simp [recoveryOwner,l,d,q] at h
    · by_cases l : j = privateLedger <;> by_cases d : j = decisions <;> by_cases q : j = quota <;>
        simp [recoveryOwner,l,d,q] at h
      subst i
      simp [recoveryPort,l,d,q]
    · cases h

private def maskLink : Link Mask Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def forwardLink : Link Bool Tape where
  toSlot | false => some (.inr (.inr ())) | true => some (.inr (.inl publicForward))
  fromSlot
    | .inr (.inr ()) => some false
    | .inr (.inl i) => if i = publicForward then some true else none
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> simp
  backward := by
    rintro (_|(i|u)) j h
    · cases h
    · by_cases here : i = publicForward
      · subst i
        simp at h
        subst j
        rfl
      · simp [here] at h
    · cases u
      cases h
      rfl

def prepare := forwardLink.subcall PrivateRowChronologyCm.flush

def block := ((maskLink.subcall InstalledPrivateRadixMaskCm.block).seq prepare).draw.seq
  (recoveryLink.drawSub CompletedChronologicalRecoveryCm.block)

structure Shares (m : Store Mask Cell) (s : Store Recovery Cell) : Prop where
  archive : s privateLedger = m capLedger
  mask : s decisions = m maskResult
  minimum : s quota = m capQuota

theorem orient (m : Store Mask Cell) (s : Store Recovery Cell) (publicTape : List Cell)
    (literal : s publicForward = publicTape) :
    prepare.Exec (bank m (parked s) publicTape.reverse) (bank m s []) (publicTape.length+1) := by
  apply forwardLink.subrun (PrivateRowChronologyCm.flush_exec publicTape [])
  · intro i
    cases i
    · rfl
    · change [] = bank m (parked s) publicTape.reverse (.inr (.inl publicForward))
      simp [bank, parked]
  · intro i
    cases i
    · rfl
    · change publicTape ++ [] = s publicForward
      rw [literal,List.append_nil]
  · rintro (_|(i|u)) h
    · rfl
    · by_cases eq : i = publicForward
      · subst i
        simp [forwardLink] at h
      · simp [bank, parked, eq]
    · cases u
      cases h

private theorem mounted {m : Store Mask Cell} {s out : Store Recovery Cell} {bits : List Bool} {work : ℕ}
    (shared : Shares m s) (recover : CompletedChronologicalRecoveryCm.block.Exec s out bits work) :
    (recoveryLink.drawSub CompletedChronologicalRecoveryCm.block).Exec
      (bank m s []) (bank (installed m out) out []) bits work := by
  apply recoveryLink.drawRun recover
  · intro i
    by_cases l : i = privateLedger
    · subst i
      exact shared.archive
    · by_cases d : i = decisions
      · subst i
        exact shared.mask
      · by_cases q : i = quota
        · subst i
          exact shared.minimum
        · simp [Link.get, recoveryLink, recoveryPort, bank, l, d, q]
  · intro i
    by_cases l : i = privateLedger
    · subst i
      simp [Link.get, recoveryLink, recoveryPort, bank, installed]
    · by_cases d : i = decisions
      · subst i
        simp [Link.get, recoveryLink, recoveryPort, bank, installed, l, Ne.symm separateLD]
      · by_cases q : i = quota
        · subst i
          simp [Link.get, recoveryLink, recoveryPort, bank, installed, l, d, Ne.symm separateLQ, Ne.symm separateDQ]
        · simp [Link.get, recoveryLink, recoveryPort, bank, l, d, q]
  · rintro (i|(i|u)) h
    · change recoveryOwner (.inl i) = none at h
      by_cases l : i = capLedger
      · simp only [recoveryOwner, l, ite_true] at h
        cases h
      · by_cases d : i = maskResult
        · simp only [recoveryOwner, d, ite_true] at h
          cases h
        · by_cases q : i = capQuota
          · simp only [recoveryOwner, q, ite_true] at h
            cases h
          · simp [bank, installed, l, d, q]
    · change (if i = privateLedger ∨ i = decisions ∨ i = quota then none else some i) = none at h
      by_cases sharedPort : i = privateLedger ∨ i = decisions ∨ i = quota
      · simp [bank, sharedPort]
      · simp [sharedPort] at h
    · cases u
      rfl

theorem joined {start ready : Store Mask Cell} {s out : Store Recovery Cell}
    {bits : List Bool} {maskWork work : ℕ}
    (masked : InstalledPrivateRadixMaskCm.block.Exec start ready maskWork) (publicTape : List Cell)
    (forward : s publicForward = publicTape) (shared : Shares ready s)
    (recover : CompletedChronologicalRecoveryCm.block.Exec s out bits work) :
    block.Exec (bank start (parked s) publicTape.reverse) (bank (installed ready out) out []) bits
      (maskWork+1+(publicTape.length+1)+1+work) := by
  have first := maskLink.subrun masked (m := bank start (parked s) publicTape.reverse)
    (s := bank ready (parked s) publicTape.reverse) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  have opened := orient ready s publicTape forward
  simpa only [block, List.nil_append] using (first.seq opened).draw.seq (mounted shared recover)

@[expose] def entries (rs : List PrivateRow) (certs : List Certificate) : List CompletedPrivatePrefixCm.Entry :=
  rs.map fun r => (FullPrivateParityCm.augmented r, PrivateCompletionMaskCm.complete certs r)

theorem entry_rows (rs : List PrivateRow) (certs : List Certificate) :
    CompletedPrivatePrefixCm.allRows (entries rs certs) = rs.map FullPrivateParityCm.augmented := by
  simp only [CompletedPrivatePrefixCm.allRows, entries, List.map_map, Function.comp_def]

theorem entry_mask (rs : List PrivateRow) (certs : List Certificate) :
    CompletedPrivatePrefixCm.decisionBits (entries rs certs) = PrivateRadixCompletionCm.mask (covered certs) rs := by
  simp only [CompletedPrivatePrefixCm.decisionBits, entries, List.map_map, Function.comp_def,
    PrivateCompletionMaskCm.complete, PrivateRadixCompletionCm.mask]

@[expose] def publicData (qs : List CorrectedPrivateSurveyCm.Public) :=
  batch CorrectedPrivateSurveyCm.input (qs.map Sum.inr)

def recoveryStart (rs : List PrivateRow) (certs : List Certificate)
    (qs : List CorrectedPrivateSurveyCm.Public) (target : ℕ)
    (compact : Store Compact.Stack Cell) (rational : Store CompletedChronologicalRecoveryCm.Pub Cell)
    (field : Store CompletedChronologicalRecoveryCm.Itinerary Cell) :=
  let sparse := CompletedChronologicalSparseCm.start (entries rs certs) qs target
  CompletedChronologicalRecoveryCm.store sparse
    (CompletedChronologicalRecoveryCm.recoveryInput sparse compact rational field)

theorem output_mask (m : Store Cap Cell) (rs : List PrivateRow) (certs : List Certificate) (w last : ℕ)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w) :
    InstalledPrivateRadixMaskCm.output m w last certs rs maskResult = PrivateRadixCompletionCm.mask (covered certs) rs :=
  decoded_mask w (covered certs) rs ticketFit

theorem collected (m : Store Cap Cell) (rs : List PrivateRow) (certs : List Certificate) (w last q : ℕ)
    (qs : List CorrectedPrivateSurveyCm.Public)
    (compact : Store Compact.Stack Cell) (rational : Store CompletedChronologicalRecoveryCm.Pub Cell)
    (field : Store CompletedChronologicalRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w) :
    Shares (InstalledPrivateRadixMaskCm.output m w last certs rs) (recoveryStart rs certs qs q compact rational field) := by
  constructor
  · change (ChronologicalPrivateSlotCm.privateStream (CompletedPrivatePrefixCm.allRows (entries rs certs))).reverse =
      m (.inl PrivateArchiveCapMountCm.ledger)
    rw [entry_rows, archive]
    congr 1
    simp only [ChronologicalPrivateSlotCm.privateStream, PrivateArchiveCapCm.stream, PrivateArchiveCapCm.encode,
      batch,List.flatMap_map]
  · change CompletedPrivatePrefixCm.decisionBits (entries rs certs) =
      InstalledPrivateRadixMaskCm.output m w last certs rs maskResult
    rw [entry_mask, output_mask m rs certs w last ticketFit]
  · exact minimum.symm

theorem recovery_forward (rs : List PrivateRow) (certs : List Certificate)
    (qs : List CorrectedPrivateSurveyCm.Public) (q : ℕ) (compact : Store Compact.Stack Cell)
    (rational : Store CompletedChronologicalRecoveryCm.Pub Cell) (field : Store CompletedChronologicalRecoveryCm.Itinerary Cell) :
    recoveryStart rs certs qs q compact rational field publicForward = publicData qs := by rfl

/-- Mount a physically reached mask on the existing gated recovery
caller, preserving its exact consumed coins and canonical output. -/
theorem with_mask (m : Store Cap Cell) (rs : List PrivateRow) (certs : List Certificate) (w last q : ℕ)
    (qs : List CorrectedPrivateSurveyCm.Public)
    (compact : Store Compact.Stack Cell) (rational : Store CompletedChronologicalRecoveryCm.Pub Cell)
    (field : Store CompletedChronologicalRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w)
    {out : Store Recovery Cell} {maskWork work : ℕ} {bits : List Bool} {result : Option ℕ} {N : ℕ}
    (masked : InstalledPrivateRadixMaskCm.block.Exec (InstalledPrivateRadixMaskCm.input m w certs)
      (InstalledPrivateRadixMaskCm.output m w last certs rs) maskWork)
    (recover : CompletedChronologicalRecoveryCm.block.Exec
      (recoveryStart rs certs qs q compact rational field) out bits work)
    (returns : ∀ i, out (CompletedChronologicalRecoveryCm.publicSlot i) = Compact.output N result i) :
    let final := bank (installed (InstalledPrivateRadixMaskCm.output m w last certs rs) out) out []
    block.Exec (bank (InstalledPrivateRadixMaskCm.input m w certs)
      (parked (recoveryStart rs certs qs q compact rational field)) (publicData qs).reverse) final bits
      (maskWork+1+((publicData qs).length+1)+1+work) ∧
      ∀ i, final (publicSlot i) = Compact.output N result i :=
  ⟨joined masked (publicData qs) (recovery_forward rs certs qs q compact rational field)
    (collected m rs certs w last q qs compact rational field archive minimum ticketFit) recover, by
      intro i
      simpa only [publicSlot, CompletedChronologicalRecoveryCm.publicSlot, bank, privateLedger, decisions, quota,
        Sum.inl_ne_inr, false_or, ite_false] using returns i⟩

def start (m : Store Cap Cell) (rs : List PrivateRow) (certs : List Certificate)
    (qs : List CorrectedPrivateSurveyCm.Public) (w q : ℕ)
    (compact : Store Compact.Stack Cell) (rational : Store CompletedChronologicalRecoveryCm.Pub Cell)
    (field : Store CompletedChronologicalRecoveryCm.Itinerary Cell) :=
  bank (InstalledPrivateRadixMaskCm.input m w certs)
    (parked (recoveryStart rs certs qs q compact rational field)) (publicData qs).reverse

/-- When the gate or sparse status fails, publish the canonical empty
result after exactly the sparse phase's own bit consumption. -/
theorem rejected (m : Store Cap Cell) (rs : List PrivateRow) (certs : List Certificate) (w last q N : ℕ)
    (qs : List CorrectedPrivateSurveyCm.Public) (c : ReachedRecoverStageCm.Scratch)
    (p : Store CompletedChronologicalRecoveryCm.Pub Cell) (f : Store CompletedChronologicalRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w)
    {maskWork work : ℕ} {bits : List Bool} {after : Store CompletedChronologicalSparseCm.Tape Cell}
    (masked : InstalledPrivateRadixMaskCm.block.Exec (InstalledPrivateRadixMaskCm.input m w certs)
      (InstalledPrivateRadixMaskCm.output m w last certs rs) maskWork)
    (sparse : CompletedChronologicalSparseCm.block.Exec
      (CompletedChronologicalSparseCm.start (entries rs certs) qs q) after bits work)
    (off : ¬ CompletedChronologicalRecoveryCm.ready after ∨ ¬ CompletedChronologicalRecoveryCm.solved after)
    (blankFactor : f factorPort = []) (blankStatus : f statusPort = []) :
    ∃ final, block.Exec (start m rs certs qs w q (ReachedRecoverStageCm.initial N c) p f) final bits
      (maskWork+1+((publicData qs).length+1)+1+(work+1+(CompletedChronologicalRecoveryCm.emptyPrice N c+2))) ∧
      ∀ i, final (publicSlot i) = Compact.output N none i := by
  obtain ⟨stopped,canonical⟩ := CompletedChronologicalRecoveryCm.bypass sparse off N c p f blankFactor blankStatus
  have mounted := with_mask m rs certs w last q qs (ReachedRecoverStageCm.initial N c) p f
    archive minimum ticketFit masked stopped canonical
  exact ⟨_,mounted.1,mounted.2⟩

/-- A measured short private prefix returns empty before any sparse
mark or solver randomness can be consumed. -/
theorem quota_rejected (m : Store Cap Cell) (rs : List PrivateRow) (certs : List Certificate) (w last q N : ℕ)
    (qs : List CorrectedPrivateSurveyCm.Public) (c : ReachedRecoverStageCm.Scratch)
    (p : Store CompletedChronologicalRecoveryCm.Pub Cell) (f : Store CompletedChronologicalRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w)
    {maskWork : ℕ} (masked : InstalledPrivateRadixMaskCm.block.Exec (InstalledPrivateRadixMaskCm.input m w certs)
      (InstalledPrivateRadixMaskCm.output m w last certs rs) maskWork)
    (short : (CompletedPrivatePrefixCm.retained (entries rs certs)).length < q)
    (blankFactor : f factorPort = []) (blankStatus : f statusPort = []) :
    ∃ final, block.Exec (start m rs certs qs w q (ReachedRecoverStageCm.initial N c) p f) final []
      (maskWork+1+((publicData qs).length+1)+1+
        ((CompletedChronologicalSparseCm.preparePrice (entries rs certs) q+1+(1+2))+
          1+(CompletedChronologicalRecoveryCm.emptyPrice N c+2))) ∧
      ∀ i, final (publicSlot i) = Compact.output N none i := by
  let retained := CompletedPrivatePrefixCm.retained (entries rs certs)
  have notReady : ¬ CompletedChronologicalRecoveryCm.ready (CompletedChronologicalSparseCm.prepared retained qs q) := by
    change (Compact.bin (decide (q ≤ retained.length)).toNat).head? ≠ some (.bit true)
    rw [decide_eq_false (Nat.not_le_of_lt short)]
    decide
  exact rejected m rs certs w last q N qs c p f archive minimum ticketFit masked
    (CompletedChronologicalSparseCm.reject (entries rs certs) qs q short) (.inl notReady) blankFactor blankStatus

/-- Produce the mask from the actual certificate frames and capped
archive, then run the given gated completion and recovery receipt. -/
theorem exec {valid : ℕ → BitXCode.T → Prop} (m : Store Cap Cell)
    (rs : List PrivateRow) (certified : List (PrivateCompletionDictionaryCm.ReachedTag valid)) (w M q : ℕ)
    (qs : List CorrectedPrivateSurveyCm.Public) (compact : Store Compact.Stack Cell)
    (rational : Store CompletedChronologicalRecoveryCm.Pub Cell) (field : Store CompletedChronologicalRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q)
    (room : 0 < M) (count : rs.length.size ≤ M)
    (fit : ∀ r ∈ rs, TreeIO.width (PrivateCompletionMaskCm.record r) ≤ M ∧
      Survey.wr (primes r) ≤ M ∧ PrivateRadixQueriesCm.projectFee r ≤ M)
    (rowWidth : Survey.largest (rs.map primes) ≤ w) (numericWidth : w ≤ M)
    (keyFit : ∀ c ∈ keys (rs.map primes) 0, c < 2^w)
    (ticketFit : (keys (rs.map primes) 0).length ≤ 2^w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records certified,
      PrivateRadixQueriesCm.primeKey c.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ M)
    {out : Store Recovery Cell} {work : ℕ} {bits : List Bool} {result : Option ℕ} {N : ℕ}
    (recover : CompletedChronologicalRecoveryCm.block.Exec
      (recoveryStart rs (PrivateCompletionDictionaryCm.records certified) qs q compact rational field) out bits work)
    (returns : ∀ i, out (CompletedChronologicalRecoveryCm.publicSlot i) = Compact.output N result i) :
    let certs := PrivateCompletionDictionaryCm.records certified
    ∃ final, block.Exec (start m rs certs qs w q compact rational field) final bits
      (InstalledPrivateRadixMaskCm.bound w M certs rs+1+((publicData qs).length+1)+1+work) ∧
      ∀ i, final (publicSlot i) = Compact.output N result i := by
  intro certs
  obtain ⟨last, masked, _⟩ := InstalledPrivateRadixMaskCm.exec m rs certified w M archive
    room count fit rowWidth numericWidth keyFit ticketFit certFit
  have done := with_mask m rs certs w last q qs compact rational field archive minimum ticketFit masked recover returns
  exact ⟨_,done.1,done.2⟩

end RadixCompletionRecoveryCm

#print axioms RadixCompletionRecoveryCm.orient
#print axioms RadixCompletionRecoveryCm.collected
#print axioms RadixCompletionRecoveryCm.with_mask
#print axioms RadixCompletionRecoveryCm.rejected
#print axioms RadixCompletionRecoveryCm.quota_rejected
#print axioms RadixCompletionRecoveryCm.exec
