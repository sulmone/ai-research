/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddOrdinarySupplyCm
public import NarrowOddTargetDenseSupplyCm
public import NarrowOddTargetCommitQueueCm
public import NarrowHistoryProducerCm
public import MixedProbeBooksCm

public section

/-! Keep the physical NarrowHistory dispatcher and reached source
producer. Route its ordinary lookup, target requests, 2-slot-shifted
GroupedAux field book (so `r.archive.field = i + 2` matches slot `i` of
the unshifted GroupedAux book), two journals, and failure latch directly
into the odd-certificate continuation. -/
noncomputable section
namespace NarrowOddHistoryCallbackCm

open BitTape BitXCode BitYCost BitTape.Packing
open NarrowHistoryDensePortsCm (History historySetup historyLedger historyKeys historyFailure)
open ExpandedRadixRecoveryCm (injection)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9500000
set_option synthInstance.maxSize 182000
open scoped Classical

abbrev Base := NarrowHistoryDensePortsCm.Tape
abbrev Source := NarrowOddSourceLapCm.Tape
abbrev Dense := NarrowOddTargetDenseSupplyCm.Tape
abbrev Queue := NarrowOddTargetCommitQueueCm.Tape
abbrev Fence := NarrowBandTargetFencesCm.Port
abbrev Extra := Source⊕(Dense⊕(Queue⊕(Fence⊕Pair.Port)))
abbrev Tape := Base⊕Extra

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def legacy := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

@[expose] def sourcePort : NarrowOddOrdinarySupplyCm.Tape→Tape
  | .inl p => .inl (NarrowHistoryBulkInputCm.bulkAt p)
  | .inr p => .inr (.inl p)

@[expose] def sourceLink := injection sourcePort (by
  rintro (i|i) (j|j) h <;> cases h <;> rfl)

@[expose] def chronoContext : Tape := .inr (.inl (.inr (.inl .ctx)))
@[expose] def sourceLog : Tape := sourcePort NarrowOddOrdinarySupplyCm.certificateAt

@[expose] def oldRequests : Tape := .inl (.inr (.inl (.inl NarrowBandWindowRequestMountCm.queryAt)))
@[expose] def oldWidth : Tape := .inl NarrowHistoryDensePortsCm.pairCtxAt

@[expose] def densePort (p : Dense) : Tape :=
  if p=NarrowOddTargetDenseSupplyCm.journalAt then sourceLog
  else if p=NarrowOddTargetDenseSupplyCm.requestAt then oldRequests
  else if p=NarrowOddTargetDenseSupplyCm.widthAt then oldWidth
  else .inr (.inr (.inl p))

@[expose] def denseLink := injection densePort (by
  intro i j h
  unfold densePort at h
  split_ifs at h <;> first | cases h <;> simp_all [sourceLog,sourcePort,oldRequests,oldWidth] |
    simp_all [sourceLog,sourcePort,oldRequests,oldWidth])

@[expose] def fencePort : Fence→Tape
  | .requests => oldRequests
  | .output => densePort NarrowOddTargetDenseSupplyCm.fenceAt
  | p => .inr (.inr (.inr (.inr (.inl p))))

@[expose] def fenceLink := injection fencePort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)

/-- Dedicated `Pair.Port` scratch bank in `Extra` used to build the 2-slot-shifted
GroupedAux probe book before `NarrowOddTargetCommitQueueCm.block`. -/
@[expose] def shiftPort (p : Pair.Port) : Tape := .inr (.inr (.inr (.inr (.inr p))))

@[expose] def shiftLink := injection shiftPort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)

/-- Scratch tape holding the 2-slot-shifted GroupedAux probe book (`shiftPort .x`). -/
@[expose] def bookScratch : Tape := shiftPort .x

@[expose] def queuePort (p : Queue) : Tape :=
  if p=NarrowOddTargetCommitQueueCm.inputPort then densePort NarrowOddTargetDenseSupplyCm.outputAt
  else if p=NarrowOddTargetCommitQueueCm.bookPort then bookScratch
  else if p=NarrowOddTargetCommitQueueCm.ledgerPort then .inl (.inl historyLedger)
  else if p=NarrowOddTargetCommitQueueCm.keyPort then .inl (.inl historyKeys)
  else if p=NarrowOddTargetCommitQueueCm.failurePort then .inl (.inl historyFailure)
  else .inr (.inr (.inr (.inl p)))

@[expose] def queueLink := injection queuePort (by
  intro i j h
  unfold queuePort at h
  split_ifs at h <;>
    first | cases h <;> simp_all [densePort,bookScratch,shiftPort,historySetup,historyLedger,
      historyKeys,historyFailure,NarrowBandWindowRequestMountCm.fromQueue,
      PrivateSeededPairedBandsCm.laterKeyPort,PrivateSeededPairedBandsCm.failurePort] |
    simp_all [densePort,bookScratch,shiftPort,historySetup,historyLedger,historyKeys,
      historyFailure,NarrowBandWindowRequestMountCm.fromQueue,
      PrivateSeededPairedBandsCm.laterKeyPort,PrivateSeededPairedBandsCm.failurePort])

/-! ### 2-Slot Probe-Book Shift (`dummyBook0`, `shiftedBook`, `shiftBook`) -/

/-- Empty 0-probe vector (kept for backwards compatibility). -/
@[expose] def dummySlot : T := BitTape.Probe.Cache.vec (m := 0) Fin.elim0

/-- Single-slot empty compact probe book packet (kept for backwards compatibility). -/
@[expose] def dummyBook0 : T :=
  MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank (m := 0) (fun _ => dummySlot))

/-- Single-slot compact probe book repeating `book`'s own slot-0 probe vector
(`book.left.left.right.left`), so `shiftedBook` equals `Wave3GCompactProbeMount.encoded`
for the padded proposal tuple `(PGrp 0, PGrp 0, PGrp 0, PGrp 1, ...)`. -/
@[expose] def slot0Book (book : T) : T :=
  MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank (m := 0) (fun _ => book.left.left.right.left))

/-- Prepend two copies of `book`'s slot-0 vector (`slot0Book book`, `slot0Book book`) to `book`,
shifting slot `i` to slot `i + 2` (matching `r.archive.field = i + 2`) while ensuring slots `0, 1`
have valid non-empty printed probe vectors matching `PGrp none`. -/
@[expose] def shiftedBook (book : T) : T :=
  MixedProbeBooksCm.merged (slot0Book book) (slot0Book book) book

theorem shiftedBook_eq (book : T) :
    shiftedBook book =
      MixedProbeBooksCm.packet (.pair BitTape.Probe.Cache.choose
        (.pair book.left.left.right.left (BitTape.Probe.Cache.cons book.left.left.right.left
          (BitTape.Probe.Cache.cons book.left.left.right.left book.left.left.right.right)))) := by rfl

/-- Exact 2-slot shift identity on any well-formed compact probe book
`book = packet (bank f)`: slot `i + 2` of `shiftedBook book` equals slot `i` of `book`. -/
theorem shiftedBook_slot_add_two {m : ℕ} (f : NativeMixedLedger.FieldSlot m → T) (i : ℕ) :
    CompactProbeSlotGuardCm.slot (i + 2)
      (shiftedBook (MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank f))) =
      CompactProbeSlotGuardCm.slot i (MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank f)) := by
  cases i <;> rfl

/-- Exact `MixedProbeBooksCm.order` representation of `shiftedBook` on a GroupedAux probe book
`packet (bank (fun i => i.elim first tail))` (matching `Wave3GCompactProbeMount.encoded`). -/
theorem shiftedBook_eq_order {m : ℕ} (first : T) (tail : Fin m → T) :
    shiftedBook (MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank fun i => i.elim first tail)) =
      MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank
        (MixedProbeBooksCm.order first first first tail)) :=
  MixedProbeBooksCm.exact first first first tail

/-- Exact `Wave3GCompactProbeMount.encoded` match when a padded `(m + 2)`-slot probe family
repeats GroupedAux slot `0` (`first`) on slots `0, 1, 2` and GroupedAux tail on `3 .. m + 2`. -/
theorem shiftedBook_eq_encoded {N m : ℕ} {n : NativeMixedLedger.FieldSlot (m + 2) → ℕ}
    (P : ∀ i, NativeInitializedField.Proposal N (n i))
    (b : LateUniformProbeFamily.Tuple P)
    (first : T) (tail : Fin m → T)
    (h0 : BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (b none j)) = first)
    (h1 : BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (b (some 0) j)) = first)
    (h2 : BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (b (some 1) j)) = first)
    (hrest : ∀ j : Fin m,
      BitTape.Probe.Cache.vec (fun k => BitTape.Probe.Cache.item (b (some j.succ.succ) k)) = tail j) :
    shiftedBook (MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank fun i => i.elim first tail)) =
      Wave3GCompactProbeMount.encoded P (some b) := by
  rw [shiftedBook_eq_order]
  unfold Wave3GCompactProbeMount.encoded Wave3GCompactProbeBook.packed MixedProbeBooksCm.packet
  congr 3
  funext s
  cases s with
  | none => exact h0.symm
  | some i =>
    refine Fin.cases h1.symm (fun j => Fin.cases h2.symm (fun k => (hrest k).symm) j) i

private def shiftBookBody : T :=
  let c := T.arg.fst.fst
  let narrow := (T.literal BitTape.Probe.Cache.dispatch).mk (c.snd.fst.mk c.snd.snd)
  let wide := (T.literal BitTape.Probe.Cache.dispatch).mk (c.snd.fst.mk narrow)
  let book := (T.literal BitTape.Probe.Cache.choose).mk (c.snd.fst.mk wide)
  let made := (book.mk (.literal .nil)).mk (.literal .nil)
  made.mk (.literal (.bit true))

def shiftBookProgram : T := .pair shiftBookBody .nil
def shiftBookRun : Block Pair.Port := TreeIO.body shiftBookProgram

theorem shiftBook_counted (book : T) :
    Call shiftBookProgram book (.pair (shiftedBook book) (.bit true)) 64 := by
  apply Call.body
  let ρ := TreeIO.frame shiftBookBody book .nil
  have x : Within .arg ρ book 2 := Within.arg
  have c := x.fst.fst
  have narrow := (Within.literal (y := BitTape.Probe.Cache.dispatch)).mk (c.snd.fst.mk c.snd.snd)
  have wide := (Within.literal (y := BitTape.Probe.Cache.dispatch)).mk (c.snd.fst.mk narrow)
  have made := (Within.literal (y := BitTape.Probe.Cache.choose)).mk (c.snd.fst.mk wide)
  exact (((made.mk Within.literal).mk Within.literal).mk Within.literal).mono (by decide)

theorem shiftBook_produce (book : T) :
    shiftBookRun.Exec (TreeIO.state book true) (TreeIO.state (shiftedBook book) true)
      (TreeIO.bill shiftBookProgram book (shiftedBook book) true 64) :=
  TreeIO.one (shiftBook_counted book)

private def copyBook : Block Tape :=
  Block.copy (.inl (.inl (historySetup CompactSourcePlanCm.bookPort)) : Tape) bookScratch (by nofun)

private def armShift : Block Tape :=
  Order.Control.one (fun (_ : View Tape Cell) p =>
    if p = shiftPort .second then .push (.bit true) else .stay)

/-- Non-destructively copy the GroupedAux probe book from `Base` into `shiftPort`,
prepend two empty slots via `shiftBookProgram`, and leave `tape (shiftedBook book)` on
`bookScratch = queuePort NarrowOddTargetCommitQueueCm.bookPort`. -/
def shiftBook : Block Tape :=
  (copyBook.seq armShift).seq (shiftLink.subcall shiftBookRun)

/-- Exact work cost of `shiftBook` on `book : T`. -/
def shiftBookFee (book : T) : ℕ :=
  (3 * (TreeIO.tape book).length + 4) + 1 + 1 + 1 +
    TreeIO.bill shiftBookProgram book (shiftedBook book) true 64

/-- Store update produced by `shiftBook` on `m` (writes only `shiftPort` in `Extra`). -/
@[expose] def setShiftedBook (m : Store Tape Cell) (book : T) : Store Tape Cell :=
  fun p => match shiftLink.fromSlot p with
    | none => m p
    | some i => TreeIO.state (shiftedBook book) true i

theorem shiftBook_exec (m : Store Tape Cell) (book : T)
    (hBook : m (.inl (.inl (historySetup CompactSourcePlanCm.bookPort))) = TreeIO.tape book)
    (hClean : ∀ i : Pair.Port, m (shiftPort i) = []) :
    shiftBook.Exec m (setShiftedBook m book) (shiftBookFee book) := by
  let m1 : Store Tape Cell := fun p => if p = bookScratch then TreeIO.tape book else m p
  let m2 : Store Tape Cell := fun p => if p = shiftPort .second then [.bit true] else m1 p
  have hCopy : copyBook.Exec m m1 (3 * (TreeIO.tape book).length + 4) :=
    Block.copy_exec _ _ _ hBook (hClean .x) (by simp [m1])
      (fun p hp => by simp [m1, hp])
  have hArm : armShift.Exec m1 m2 1 := by
    apply Order.Control.exec
    intro p
    by_cases hp : p = shiftPort .second
    · subst hp
      have hne : shiftPort .second ≠ bookScratch := by nofun
      have hm1 : m1 (shiftPort .second) = [] := by
        simp only [m1, hne, ite_false]
        exact hClean .second
      simp [m2, hm1, Cmd.act]
    · simp [m2, hp, Cmd.act]
  have hRun : (shiftLink.subcall shiftBookRun).Exec m2 (setShiftedBook m book)
      (TreeIO.bill shiftBookProgram book (shiftedBook book) true 64) := by
    refine shiftLink.subrun (shiftBook_produce book) ?_ ?_ ?_
    · intro i
      cases i with
      | x =>
        change TreeIO.tape book = m2 bookScratch
        have hne : bookScratch ≠ shiftPort .second := by nofun
        simp [m2, m1, hne]
      | arg =>
        change [] = m2 (shiftPort .arg)
        have h1 : shiftPort .arg ≠ shiftPort .second := by nofun
        have h2 : shiftPort .arg ≠ bookScratch := by nofun
        simp only [m2, m1, h1, h2, ite_false]
        exact (hClean .arg).symm
      | first =>
        change [] = m2 (shiftPort .first)
        have h1 : shiftPort .first ≠ shiftPort .second := by nofun
        have h2 : shiftPort .first ≠ bookScratch := by nofun
        simp only [m2, m1, h1, h2, ite_false]
        exact (hClean .first).symm
      | second =>
        change [.bit true] = m2 (shiftPort .second)
        simp [m2]
    · intro i
      have hf := shiftLink.forward i (shiftPort i) rfl
      change TreeIO.state (shiftedBook book) true i = setShiftedBook m book (shiftPort i)
      simp only [setShiftedBook, hf]
    · intro p hp
      have hne1 : p ≠ shiftPort .second := by
        intro h; subst h; cases hp.symm.trans (shiftLink.forward .second (shiftPort .second) rfl)
      have hne2 : p ≠ bookScratch := by
        intro h; subst h; cases hp.symm.trans (shiftLink.forward .x bookScratch rfl)
      simp only [setShiftedBook, hp, m2, m1, hne1, hne2, ite_false]
  simpa only [shiftBook, shiftBookFee, Nat.add_assoc] using (hCopy.seq hArm).seq hRun

theorem setShiftedBook_bookScratch (m : Store Tape Cell) (book : T) :
    setShiftedBook m book bookScratch = TreeIO.tape (shiftedBook book) := by
  have hf := shiftLink.forward .x bookScratch rfl
  simp only [setShiftedBook, hf, TreeIO.state, Pair.setup]

theorem setShiftedBook_base (m : Store Tape Cell) (book : T) (p : Base) :
    setShiftedBook m book (.inl p) = m (.inl p) := by
  simp only [setShiftedBook]
  cases h : shiftLink.fromSlot (.inl p) with
  | none => rfl
  | some i =>
    have hb := shiftLink.backward (.inl p) i h
    cases hb

private theorem width_left_le (t : T) : TreeIO.width t.left ≤ TreeIO.width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => rw [TreeIO.pair_width]; change TreeIO.width a ≤ _; omega

private theorem width_right_le (t : T) : TreeIO.width t.right ≤ TreeIO.width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => rw [TreeIO.pair_width]; change TreeIO.width b ≤ _; omega

theorem shiftBook_rate {X : ℕ → Type} (book : ∀ N, X N → T)
    (wBook : BitYBackend.Rate 0 (fun N x => TreeIO.width (book N x))) :
    BitYBackend.Rate 0 (fun N x => shiftBookFee (book N x)) := by
  let c := BitYBackend.Rate.c (X := X)
  let baseConst : ℕ :=
    TreeIO.width BitTape.Probe.Cache.choose +
      2 * TreeIO.width BitTape.Probe.Cache.dispatch + 20
  have hShiftedWidth : BitYBackend.Rate 0 (fun N x => TreeIO.width (shiftedBook (book N x))) := by
    apply (((c 4).left wBook).add (c baseConst)).mono
    exact Filter.Eventually.of_forall fun N x => by
      have hsub1 : TreeIO.width (book N x).left.left.right.left ≤ TreeIO.width (book N x) :=
        ((width_left_le _).trans (width_right_le _)).trans ((width_left_le _).trans (width_left_le _))
      have hsub2 : TreeIO.width (book N x).left.left.right.right ≤ TreeIO.width (book N x) :=
        ((width_right_le _).trans (width_right_le _)).trans ((width_left_le _).trans (width_left_le _))
      have h1 : TreeIO.width (shiftedBook (book N x)) ≤
          3 * TreeIO.width (book N x).left.left.right.left +
            TreeIO.width (book N x).left.left.right.right + baseConst := by
        simp only [shiftedBook_eq, MixedProbeBooksCm.packet, BitTape.Probe.Cache.cons,
          TreeIO.pair_width, TreeIO.nil_width, baseConst]
        omega
      omega
  have hBill : BitYBackend.Rate 0 (fun N x =>
      TreeIO.bill shiftBookProgram (book N x) (shiftedBook (book N x)) true 64) := by
    apply ((((wBook.add hShiftedWidth).add (c 64)).add (c 2)).pow
      (TreeIO.each shiftBookProgram).choose).mono
    exact Filter.Eventually.of_forall fun N x =>
      (Nat.le_add_right _ 2).trans
        ((TreeIO.each shiftBookProgram).choose_spec (book N x) (shiftedBook (book N x)) true 64)
  have hSum := (((c 3).left wBook).add hBill).add (c 7)
  exact hSum.mono (Filter.Eventually.of_forall fun N x => by
    dsimp only [shiftBookFee]
    rw [TreeIO.tape_len]
    omega)

private def seed := Order.Control.one (fun (_ : View Tape Cell) p=>
  if p=chronoContext then .push (.bit true) else .stay)

@[expose] def setSeed (m : Store Tape Cell) := fun p=>if p=chronoContext then [.bit true] else m p

private theorem seeded (m : Store Tape Cell) (clean : m chronoContext=[]) :
    seed.Exec m (setSeed m) 1 := by
  apply Order.Control.exec
  intro i
  by_cases same : i=chronoContext
  · subst i
    simp [seed,setSeed,clean,Cmd.act]
  · simp [seed,setSeed,same,Cmd.act]

@[expose] def install {I : Type} (l : Link I Tape) (m : Store Tape Cell) (y : Store I Cell) :
    Store Tape Cell := fun p=>match l.fromSlot p with | none=>m p | some i=>y i

private theorem initialized {I : Type} [Fintype I] (l : Link I Tape) {p : Block I}
    {x y : Store I Cell} {m : Store Tape Cell} {n : ℕ}
    (ran : p.Exec x y n) (input : ∀ i,x i=l.get m i)
    (total : ∀ i,∃ p,l.toSlot i=some p) :
    (l.subcall p).Exec m (install l m y) n := by
  apply l.subrun ran input
  · intro i
    obtain ⟨p,seen⟩ := total i
    simp only [Link.get,seen,install,l.forward i p seen]
  · intro p no
    simp only [install,no]

def search (late : Bool) :=
  (((((seed.seq (sourceLink.subcall NarrowOddOrdinarySupplyCm.block)).seq
    (fenceLink.subcall NarrowBandTargetFencesCm.block)).seq
    (denseLink.subcall NarrowOddTargetDenseSupplyCm.block)).seq
    shiftBook).seq
    (queueLink.subcall (NarrowOddTargetCommitQueueCm.block late)))

private def keepBase : Tape→Bool := fun p=>p.isLeft
def wipe := Sweep.program keepBase

@[expose] def «prefix» (produce : Draw.Block Base) := NarrowHistoryDenseSearchCm.prepare.draw.seq produce

def expanded (produce : Draw.Block Base) (late : Bool) :=
  (((legacy.drawSub («prefix» produce)).seq (search late).draw).seq
    (legacy.subcall NarrowHistoryDenseCleanCm.block).draw).seq wipe.draw

def callback (produce : Draw.Block Base) (late : Bool) : Draw.Block History :=
  BitTape.Private.hide (BitTape.Private.hide (expanded produce late))

theorem searched (late : Bool) (m : Store Tape Cell) (book : T)
    {x₁ y₁ : Store NarrowOddOrdinarySupplyCm.Tape Cell}
    {x₂ y₂ : Store Fence Cell} {x₃ y₃ : Store Dense Cell} {x₄ y₄ : Store Queue Cell}
    {d₁ d₂ d₃ d₄ : ℕ}
    (blank : m chronoContext=[])
    (bookRead : (install denseLink (install fenceLink (install sourceLink (setSeed m) y₁) y₂) y₃)
      (.inl (.inl (historySetup CompactSourcePlanCm.bookPort))) = TreeIO.tape book)
    (shiftBlank : ∀ i : Pair.Port,
      (install denseLink (install fenceLink (install sourceLink (setSeed m) y₁) y₂) y₃)
        (shiftPort i) = [])
    (sources : NarrowOddOrdinarySupplyCm.block.Exec x₁ y₁ d₁)
    (issued : NarrowBandTargetFencesCm.block.Exec x₂ y₂ d₂)
    (dense : NarrowOddTargetDenseSupplyCm.block.Exec x₃ y₃ d₃)
    (writes : (NarrowOddTargetCommitQueueCm.block late).Exec x₄ y₄ d₄)
    (sourceState : ∀ i,x₁ i=sourceLink.get (setSeed m) i)
    (fencesState : ∀ i,x₂ i=fenceLink.get (install sourceLink (setSeed m) y₁) i)
    (denseState : ∀ i,x₃ i=denseLink.get (install fenceLink (install sourceLink (setSeed m) y₁) y₂) i)
    (queueState : ∀ i,x₄ i=queueLink.get
      (setShiftedBook
        (install denseLink (install fenceLink (install sourceLink (setSeed m) y₁) y₂) y₃) book) i) :
    let beforeShift := install denseLink (install fenceLink (install sourceLink (setSeed m) y₁) y₂) y₃
    let done := install queueLink (setShiftedBook beforeShift book) y₄
    (search late).Exec m done (1+1+d₁+1+d₂+1+d₃+1+shiftBookFee book+1+d₄) := by
  intro beforeShift done
  exact (((((seeded m blank).seq (initialized sourceLink sources sourceState (fun i=>⟨sourcePort i,rfl⟩))).seq
    (initialized fenceLink issued fencesState (fun i=>⟨fencePort i,rfl⟩))).seq
    (initialized denseLink dense denseState (fun i=>⟨densePort i,rfl⟩))).seq
    (shiftBook_exec beforeShift book bookRead shiftBlank)).seq
    (initialized queueLink writes queueState (fun i=>⟨queuePort i,rfl⟩))

theorem history_ports (after : Store Tape Cell) (out : Store Queue Cell) :
    let committed := install queueLink after out
    committed (.inl (.inl historyLedger))=out NarrowOddTargetCommitQueueCm.ledgerPort ∧
      committed (.inl (.inl historyKeys))=out NarrowOddTargetCommitQueueCm.keyPort ∧
      committed (.inl (.inl historyFailure))=out NarrowOddTargetCommitQueueCm.failurePort := by
  intro committed
  have a := queueLink.forward NarrowOddTargetCommitQueueCm.ledgerPort (.inl (.inl historyLedger)) rfl
  have b := queueLink.forward NarrowOddTargetCommitQueueCm.keyPort (.inl (.inl historyKeys)) rfl
  have c := queueLink.forward NarrowOddTargetCommitQueueCm.failurePort (.inl (.inl historyFailure)) rfl
  exact ⟨by simp only [committed,install,a],by simp only [committed,install,b],
    by simp only [committed,install,c]⟩

theorem reached (produce : Draw.Block Base) (late : Bool) (before : History→List Cell)
    {armed : Store Base Cell} {u : List Bool} {prefixWork settleWork : ℕ}
    (prepared : («prefix» produce).Exec (Block.fill NarrowHistoryDensePortsCm.Scratch before) armed u prefixWork)
    {settled : Store Tape Cell}
    (work : (search late).Exec (Block.fill Extra armed) settled settleWork)
    (cap : ℕ) (space : ∀ i : Extra,(settled (.inr i)).length ≤ cap) :
    let base := fun i=>settled (.inl i)
    let final := NarrowHistoryDenseCleanCm.result base
    ∃ paid,(callback produce late).Exec before final u paid := by
  intro base final
  have a := legacy.drawRun prepared
    (m:=Block.fill Extra (Block.fill NarrowHistoryDensePortsCm.Scratch before)) (s:=Block.fill Extra armed)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have bad := legacy.forward i (.inl i) rfl
        rw [h] at bad
        cases bad
      · rfl)
  let clean := Sum.elim (Block.fill NarrowHistoryDensePortsCm.Scratch final)
    (fun i : Extra=>settled (.inr i))
  have b := legacy.subrun (NarrowHistoryDenseCleanCm.reached base) (m:=settled) (s:=clean)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have bad := legacy.forward i (.inl i) rfl
        rw [h] at bad
        cases bad
      · rfl)
  have c := Sweep.exec keepBase clean cap (by
    rintro (_|i) no
    · cases no
    · exact space i)
  have finish : Sweep.retain keepBase clean=Block.fill Extra (Block.fill NarrowHistoryDensePortsCm.Scratch final) := by
    funext p
    rcases p with i|i <;> rfl
  rw [finish] at c
  have run := ((a.seq work.draw).seq b.draw).seq c.draw
  have cooked := BitTape.Private.hide_exec (P:=expanded produce late) (by
    simpa only [expanded,wipe,List.append_nil] using run)
  exact ⟨_,BitTape.Private.hide_exec cooked⟩

def fixed (late : Bool) := callback NarrowHistoryProducerCm.fixedBlock late

end NarrowOddHistoryCallbackCm

#print axioms NarrowOddHistoryCallbackCm.shiftedBook_slot_add_two
#print axioms NarrowOddHistoryCallbackCm.shiftedBook_eq_order
#print axioms NarrowOddHistoryCallbackCm.shiftedBook_eq_encoded
#print axioms NarrowOddHistoryCallbackCm.shiftBook_counted
#print axioms NarrowOddHistoryCallbackCm.shiftBook_exec
#print axioms NarrowOddHistoryCallbackCm.shiftBook_rate
#print axioms NarrowOddHistoryCallbackCm.searched
#print axioms NarrowOddHistoryCallbackCm.history_ports
#print axioms NarrowOddHistoryCallbackCm.reached
