/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedLedgersCm

public section

/-! The sparse reader aliases both the producer's measured count and
its opaque frame archive. The matched signed archive stays resident. -/
noncomputable section
namespace PrivateMixedSparsePortCm

open BitTape BitXCode BitTape.Packing
open ExpandedLedgerSurveyCm (Record rows frame row cost)
open DescendantExpandedSparseCm (Count Frames Sparse answerAt statusAt frameSource gateFee frameFee sparseCoins sparseAnswer)
open PrivateMixedLedgersCm (countPort signedPort)

set_option maxRecDepth 35000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 100000

abbrev Producer := PrivateMixedLedgersCm.Port
abbrev Solver := DescendantExpandedSparseCm.Port
abbrev Port := Producer ⊕ Solver

local instance : DecidableEq Producer := Classical.decEq _
local instance : DecidableEq Solver := Classical.decEq _
local instance : DecidableEq Count := Classical.decEq _
local instance : DecidableEq Frames := Classical.decEq _

@[expose] def framePort : Producer := FullExpandedFrameLedgerCm.expandedPort
private def countEntry : Solver := .inl SuccessfulDescendantMaskCm.cleanCount
private def frameEntry : Solver := .inr (.inl frameSource)

private theorem entries_distinct : countEntry≠frameEntry := by nofun
private theorem ports_distinct : countPort≠framePort := by nofun

private def link : Link Solver Port where
  toSlot p :=
    if p=countEntry then some (.inl countPort)
    else if p=frameEntry then some (.inl framePort)
    else some (.inr p)
  fromSlot
    | .inl p =>
      if p=countPort then some countEntry
      else if p=framePort then some frameEntry else none
    | .inr p => if p=countEntry ∨ p=frameEntry then none else some p
  forward := by
    intro p i h
    by_cases a : p=countEntry
    · subst p
      simp at h
      subst i
      simp
    by_cases b : p=frameEntry
    · subst p
      simp [entries_distinct.symm] at h
      subst i
      simp [ports_distinct.symm]
    · simp [a,b] at h
      subst i
      simp [a,b]
  backward := by
    rintro (p|p) i h
    · by_cases a : p=countPort
      · subst p
        simp at h
        subst i
        simp
      by_cases b : p=framePort
      · subst p
        simp [ports_distinct.symm] at h
        subst i
        simp [entries_distinct.symm]
      · simp [a,b] at h
    · by_cases a : p=countEntry ∨ p=frameEntry
      · simp [a] at h
      · simp [a] at h
        subst i
        simp [not_or.mp a]

@[expose] def bank (prod : Store Producer Cell) (solver : Store Solver Cell) : Store Port Cell :=
  Sum.elim prod solver

private def counts (prod : Store Producer Cell) : Store Count Cell :=
  fun p=>if p=SuccessfulDescendantMaskCm.cleanCount then prod countPort else []

private def frames (prod : Store Producer Cell) : Store Frames Cell :=
  fun p=>if p=frameSource then prod framePort else []

def state (prod : Store Producer Cell) (sparse : Store Sparse Cell) (quota ready : List Cell) :
    Store Port Cell :=
  bank prod (DescendantExpandedSparseCm.bank (counts prod) (frames prod) sparse quota ready [])

private theorem wired (prod : Store Producer Cell) (sparse : Store Sparse Cell) (quota ready : List Cell)
    (p : Solver) :
    DescendantExpandedSparseCm.bank (counts prod) (frames prod) sparse quota ready [] p =
      link.get (state prod sparse quota ready) p := by
  rcases p with p|p
  · by_cases e : p=SuccessfulDescendantMaskCm.cleanCount
    · subst p
      simp [link, Link.get, state, bank, DescendantExpandedSparseCm.bank, counts, countEntry]
    · simp [link, Link.get, state, bank, DescendantExpandedSparseCm.bank, counts, countEntry, frameEntry, e]
  · rcases p with p|p
    · by_cases e : p=frameSource
      · subst p
        simp [link, Link.get, state, bank, DescendantExpandedSparseCm.bank, frames, countEntry, frameEntry]
      · simp [link, Link.get, state, bank, DescendantExpandedSparseCm.bank, frames, countEntry, frameEntry, e]
    · simp [link, Link.get, state, bank, countEntry, frameEntry]

private theorem preserved (prod : Store Producer Cell) (old new : Store Sparse Cell)
    (quota ready : List Cell) (p : Port) (h : link.fromSlot p=none) :
    state prod old quota [] p=state prod new [] ready p := by
  rcases p with p|p
  · rfl
  · change (if p=countEntry ∨ p=frameEntry then none else some p)=none at h
    by_cases e : p=countEntry ∨ p=frameEntry
    · rcases e with rfl|rfl <;> rfl
    · simp [e] at h

def block := link.drawSub DescendantExpandedSparseCm.block
@[expose] def answerPort : Port := .inr (.inr (.inr (.inl answerAt)))
@[expose] def statusPort : Port := .inr (.inr (.inr (.inl statusAt)))
@[expose] def recoveryPort : Port := .inl signedPort

theorem short (prod : Store Producer Cell) {n q : ℕ}
    (measured : prod countPort=Compact.bin n) (below : n<q) :
    block.Exec (state prod (ExpandedSparseCm.start [] 0) (Compact.bin q) [])
      (state prod (ExpandedSparseCm.start [] n) [] []) [] (gateFee n q+1+3) := by
  have m : counts prod SuccessfulDescendantMaskCm.cleanCount=Compact.bin n := by
    simpa [counts] using measured
  have ran := DescendantExpandedSparseCm.short (counts prod) (frames prod) n q m below
  exact link.drawRun ran (wired prod _ _ _) (wired prod _ _ _) (preserved prod _ _ _ _)

theorem solve (prod : Store Producer Cell) (rs : List Record)
    {n q : ℕ} (positive : 0<q) (quota : q≤n) (fit : n≤(rows rs).length)
    (measured : prod countPort=Compact.bin n)
    (stored : prod framePort=(ExpandedSignedLedgerAppendCm.stream rs).reverse)
    (limit : ℕ) (context : 0<limit) (countFit : rs.length.size≤limit)
    (localFits : ∀ r ∈ rs, TreeIO.width (frame r)≤limit ∧ Survey.wr (row r)≤limit ∧ cost r≤limit)
    (fair : Stream) (cursor : ℕ) :
    let coins := sparseCoins rs n fair cursor
    let answer := sparseAnswer rs (Nat.lt_of_lt_of_le positive quota) fit fair cursor
    ∃ out, block.Exec (state prod (ExpandedSparseCm.start [] 0) (Compact.bin q) [])
        (state prod out [] [.bit true]) coins
        (gateFee n q+1+(frameFee rs+1+ExpandedSparseCm.price rs n limit+2)) ∧
      Draw.Covers fair cursor coins ∧
      state prod out [] [.bit true] answerPort =
        Validate.binary (MaterializedRecordEncoder.width (rows rs)) answer ∧
      state prod out [] [.bit true] statusPort = [.bit answer.isSome] ∧
      state prod out [] [.bit true] recoveryPort = prod signedPort := by
  intro coins answer
  have m : counts prod SuccessfulDescendantMaskCm.cleanCount=Compact.bin n := by
    simpa [counts] using measured
  have s : frames prod frameSource=(ExpandedSignedLedgerAppendCm.stream rs).reverse := by
    simpa [frames] using stored
  obtain ⟨out,ran,cover,reply,status⟩ := DescendantExpandedSparseCm.solve (counts prod) (frames prod) rs
    positive quota fit m s limit context countFit localFits fair cursor
  exact ⟨out,link.drawRun ran (wired prod _ _ _) (wired prod _ _ _) (preserved prod _ _ _ _),
    cover,reply,status,rfl⟩

end PrivateMixedSparsePortCm

#print axioms PrivateMixedSparsePortCm.short

#print axioms PrivateMixedSparsePortCm.solve
