/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSourceRepliesCm

public section

/-! The source fence emitter and regroup scan share one forward tape.
The scan drains Brown's actual ticketed result and keeps the radix table. -/
noncomputable section
namespace BulkMatchedJoinCm

open BitTape BitXCode BitTape.Packing
open BandShellRequestsCm (Request labels)
open BulkMarkedRadixCm (Entry)
open NarrowSourceRepliesFencesCm (span)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 35000
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 100000

abbrev Table := BulkMarkedRadixCm.Tape
abbrev Replies := NarrowSourceRepliesCm.Tape
abbrev Tape := Table ⊕ (Walk.Port ⊕ Replies)

@[expose] def bank (lookup : Store Table Cell) (fences : Store Walk.Port Cell) (localState : Store Replies Cell) :
    Store Tape Cell := Sum.elim lookup (Sum.elim fences localState)

@[expose] def resultAt : Tape := .inr (.inr NarrowSourceRepliesPairCm.ledgerAt)

private def emitLink : Link Walk.Port Tape where
  toSlot i:=some (.inr (.inl i))
  fromSlot | .inr (.inl i)=>some i | _=>none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_|(_|_)) _ h; cases h; cases h; rfl; cases h

private def choosePort (p : Replies) : Tape :=
  if p=NarrowSourceRepliesPairCm.fencesAt then .inr (.inl .src)
  else if p=NarrowSourceRepliesPairCm.repliesAt then .inl (.inl .result)
  else .inr (.inr p)

private theorem different : NarrowSourceRepliesPairCm.fencesAt≠NarrowSourceRepliesPairCm.repliesAt := by nofun

private def chooseLink := injection choosePort (by
  intro a b h
  unfold choosePort at h
  split_ifs at h
  all_goals cases h
  all_goals simp_all)

def block := (emitLink.subcall NarrowSourceRepliesFencesCm.block).seq
  (chooseLink.subcall NarrowSourceRepliesCm.block)

@[expose] def drained (state : Store Table Cell) : Store Table Cell
  | .inl .result=>[]
  | p=>state p

private theorem noPort (p : Tape) (h : chooseLink.fromSlot p=none) (i : Replies)
    (same : choosePort i=p) : False := by
  rw [chooseLink.forward i p (congrArg some same)] at h
  cases h

theorem reached (w b M : ℕ) (es : List Entry) (rs : List Request) (total : span rs<2^w)
    (bounds : ∀ j∈NarrowSourceRepliesFencesCm.boundedJobs w 0 rs (by simpa using total),
      NarrowSourceRepliesFencesCm.room j≤M ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.input j)≤M ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.context j)≤M ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.endContext j)≤M ∧
      (NarrowSourceRepliesFencesCm.output j).length≤M)
    (dataFit : ∀ e∈es,(TreeIO.word e.witness.tree).length≤b) (prior : List Cell) :
    let lookup := BulkMarkedRadixCm.done w es (rs.flatMap labels)
    let recipeState := Walk.place (batch BandShellRequestsCm.input rs) (.pair (num 0) (num w)) []
    let previous := NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] prior
    ∃ items paid, items.map NarrowSourceRepliesCm.Item.source=rs ∧
      (∀ s∈items,s.good) ∧ NarrowSourceRepliesCm.exactHits w es 0 items ∧
      block.Exec (bank lookup recipeState previous)
        (bank (drained lookup) (Walk.place [] (.pair (num (span rs)) (num w)) [])
          (NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] ((NarrowSourceRepliesCm.archive items).reverse++prior))) paid := by
  intro lookup recipeState previous
  let ctx := T.pair (num (span rs)) (num w)
  let raw := BitTape.output w (NarrowSourceRepliesFencesCm.fences w 0 rs)
  have formatted := NarrowSourceRepliesFencesCm.reached w 0 M rs
    (by simpa only [Nat.zero_add] using total) bounds
  simp only [Nat.zero_add] at formatted
  have a := emitLink.subrun formatted (m:=bank lookup recipeState previous)
    (s:=bank lookup (Walk.place raw ctx []) previous)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h; rfl; cases h; rfl)
  obtain ⟨items,origin,matched,coverage,read⟩ := NarrowSourceRepliesCm.matched_band w b es rs total dataFit prior
  let done := NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] ((NarrowSourceRepliesCm.archive items).reverse++prior)
  have b := chooseLink.subrun read (m:=bank lookup (Walk.place raw ctx []) previous)
    (s:=bank (drained lookup) (Walk.place [] ctx []) done) (by
      intro p
      change NarrowSourceRepliesPairCm.bank raw (lookup (.inl .result)) [] [] [] [] [] prior p =
        bank lookup (Walk.place raw ctx []) previous (choosePort p)
      rcases p with (i|b)|(q|u)
      · cases i <;> rfl
      · cases b <;> rfl
      · cases q <;> rfl
      · cases u; rfl) (by
      intro p
      change done p=bank (drained lookup) (Walk.place [] ctx []) done (choosePort p)
      rcases p with (i|b)|(q|u)
      · cases i <;> rfl
      · cases b <;> rfl
      · cases q <;> rfl
      · cases u; rfl) (by
      rintro ((p|b)|(r|q)) off
      · cases p <;> first | rfl | exact (noPort _ off NarrowSourceRepliesPairCm.repliesAt rfl).elim
      · cases b <;> rfl
      · cases r <;> first | rfl | exact (noPort _ off NarrowSourceRepliesPairCm.fencesAt rfl).elim
      · by_cases first : q=NarrowSourceRepliesPairCm.fencesAt
        · subst q
          rfl
        by_cases second : q=NarrowSourceRepliesPairCm.repliesAt
        · subst q
          rfl
        exact (noPort _ off q (by simp [choosePort,first,second])).elim)
  exact ⟨items,_,origin,matched,coverage,a.seq b⟩

end BulkMatchedJoinCm

#print axioms BulkMatchedJoinCm.reached
