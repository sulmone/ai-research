/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripPaidCm
public import NarrowGroupQueueCm
public import Batteries.Tactic.OpenPrivate
import all NarrowGroupQueueCm

public section

/-! Execute the same grouped queue with exact bounded cleanup. The
cost never depends on previously retained rows. -/
noncomputable section
namespace NarrowGroupedStripQueueCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open BitYSource.Rank (Request)
open NarrowCarrierRankWalkCm (fuel header storage)
open NarrowCensusFieldMountCm (entries)
open NarrowCensusFieldsCm (idle archives)
open NarrowGroupQueueCm (Tape bank start lap fee preserve workStore)
open NarrowAddressRunsCm (Group requests)
open private slice seed jobs activate seedFlag paid clean from NarrowGroupQueueCm

set_option maxRecDepth 39000
set_option maxHeartbeats 7200000
set_option synthInstance.maxSize 100000

local instance : DecidableEq Tape := Classical.decEq _

theorem one {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool} {cap localFare : ℕ}
    {answers : List (Option (T×T))} {first last : List Bool} {w : Stream}
    {fields : List T} {groups : List (List T)} {work : ℕ} (prior suffix : List Cell) (clearCap : ℕ)
    (stop : suffix.head?=none ∨ suffix.head?=some .sep)
    (transcript : NarrowCarrierRankWalkCm.Transcript entry (Trial.request ctx R) bulk localFare 0 cap answers first)
    (length : answers.length=fuel R.s) (fit : answers.countP Option.isSome≤cap)
    (covered : Draw.Covers w 0 first)
    (screen : NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry) (entries 0 answers)
      fields groups (Fair.drop first.length w) last work)
    (cleanup : ∀ i : Tape,preserve i=false →
      (bank (NarrowGroupSliceCm.bank suffix [] [] [])
        (idle (storage (header (Trial.request ctx R) (fuel R.s) 0 (NarrowGroupedStripSpentCm.spare cap answers)) false
          (FieldArchiveDecodeCm.archive (entries 0 answers))) [] (archives groups++prior)) i).length≤clearCap) :
    (lap entry bulk).Exec (start (NarrowGroupSliceCm.stream (NarrowCensusStartCm.input ctx R cap) fields suffix) prior)
      (start suffix (archives groups++prior)) (first++last)
      (fee ctx R cap localFare fields work clearCap) ∧ Draw.Covers w 0 (first++last) := by
  let hdr := NarrowCensusStartCm.input ctx R cap
  let pending := NarrowGroupSliceCm.stream hdr fields suffix
  let jobsTape := batch id fields
  let sliced := bank (NarrowGroupSliceCm.bank suffix (tape hdr) jobsTape [])
    (idle (fun _=>[]) [] prior)
  let seeded := bank (NarrowGroupSliceCm.bank suffix [] jobsTape [])
    (idle (NarrowCarrierRankWalkCm.bank (TreeIO.state hdr false) (fun _=>[]) []) [] prior)
  let loaded := bank (NarrowGroupSliceCm.bank suffix [] [] [])
    (idle (NarrowCarrierRankWalkCm.bank (TreeIO.state hdr false) (fun _=>[]) []) jobsTape prior)
  let live := bank (NarrowGroupSliceCm.bank suffix [] [] []) (NarrowPaidGroupCm.initial ctx R cap jobsTape prior)
  let spare := NarrowGroupedStripSpentCm.spare cap answers
  have handled := NarrowGroupedStripPaidCm.reached prior transcript length fit covered screen
  obtain ⟨ran,fair⟩ := handled
  let kept := FieldArchiveDecodeCm.archive (entries 0 answers)
  let result := bank (NarrowGroupSliceCm.bank suffix [] [] [])
    (idle (storage (header (Trial.request ctx R) (fuel R.s) 0 spare) false kept) [] (archives groups++prior))
  have a := slice.subrun (NarrowGroupSliceCm.reached hdr fields suffix stop) (m:=start pending prior)
    (s:=sliced) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have bad := h.symm.trans (slice.forward i (.inl i) rfl)
        cases bad
      · rfl)
  have b : seed.Exec sliced seeded (4*(tape hdr).length+7) :=
    Block.move_exec _ _ _ rfl rfl rfl rfl (by
      rintro (i|p) off no
      · cases i <;> first | rfl | exact (off rfl).elim
      · rcases p with ((c|p)|u)
        · rcases c with (p|(p|u))
          · cases p <;> first | rfl | exact (no rfl).elim
          · rfl
          · rfl
        · rfl
        · rfl)
  have c : jobs.Exec seeded loaded (4*jobsTape.length+7) :=
    Block.move_exec _ _ _ rfl rfl rfl rfl (by
      rintro (i|(p|_)) off no
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl
      · exact (no rfl).elim)
  have arm : activate.Exec loaded live 1 := by
    apply Order.Control.exec
    intro i
    by_cases armTape : i=seedFlag
    · subst i
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right armTape]
      rcases i with (_|((c|_)|_))
      · rfl
      · rcases c with (p|(p|u))
        · cases p <;> first | rfl | exact (armTape rfl).elim
        · rfl
        · rfl
      · rfl
      · rfl
  have go := paid.drawRun ran (m:=live) (s:=result)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|i) off
      · rfl
      · have bad := off.symm.trans (paid.forward i (.inr i) rfl)
        cases bad)
  have cleanRun := Sweep.exec preserve result clearCap cleanup
  have exact : Sweep.retain preserve result=start suffix (archives groups++prior) := by
    funext i
    by_cases h : i=NarrowGroupQueueCm.more
    · subst i
      simp [Sweep.retain,preserve,NarrowGroupQueueCm.more,NarrowGroupQueueCm.output,result,start,bank,NarrowGroupSliceCm.bank]
    · by_cases e : i=NarrowGroupQueueCm.output
      · subst i
        simp [Sweep.retain,preserve,NarrowGroupQueueCm.more,NarrowGroupQueueCm.output,result,start,bank,idle,NarrowCensusFieldsCm.bank,archives,
          NarrowCensusFieldsCm.archivesAt,NarrowCensusFieldMountCm.store,Walk.bank]
      · unfold Sweep.retain
        rw [show preserve i=false by simp [preserve,h,e]]
        rcases i with (i|(i|i))
        · cases i <;> first | rfl | exact (h rfl).elim
        · rcases i with (_|(f|(p|b)))
          · rfl
          · cases f <;> rfl
          · cases p <;> first | rfl | exact (e rfl).elim
          · cases b <;> rfl
        · rfl
  rw [exact] at cleanRun
  exact ⟨by simpa only [lap,clean,fee,List.nil_append,List.append_nil,Nat.add_assoc,hdr,pending,jobsTape] using
    (((((a.seq b).seq c).seq arm).draw.seq go).seq cleanRun.draw),fair⟩


theorem scratch_only {N : ℕ} (g : Group N) (spare : ℕ) (answers : List (Option (T×T)))
    (read : List (List T)) (pending prior : List Cell) (i : Tape) (cleanup : preserve i=false) :
    workStore g spare answers read pending prior i=workStore g spare answers read pending [] i := by
  rcases i with (i|((j|(k|(p|b)))|u))
  · rfl
  · rfl
  · rfl
  · cases p <;> try rfl
    have bad : preserve NarrowGroupQueueCm.output=false := cleanup
    simp [preserve] at bad
  · rfl
  · rfl

inductive Trace {N : ℕ} (entry : T) (bulk : Bool) (cap : ℕ) :
    List (Group N) → List Cell → Stream → List Bool → ℕ → Prop
  | done (w : Stream) : Trace entry bulk cap [] [] w [] 0
  | next {g : Group N} {gs : List (Group N)} {localFare work clearCap : ℕ}
      {answers : List (Option (T×T))} {read : List (List T)} {out : List Cell}
      {first last later : List Bool} {w : Stream} {remaining : ℕ}
      (rational : NarrowCarrierRankWalkCm.Transcript entry (Trial.request g.head.ctx g.head.request)
        bulk localFare 0 cap answers first)
      (length : answers.length=fuel g.head.request.s) (fit : answers.countP Option.isSome≤cap)
      (covered : Draw.Covers w 0 first)
      (screen : NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry)
        (entries 0 answers) g.raw read (Fair.drop first.length w) last work)
      (cleanup : ∀ i,preserve i=false →
        (workStore g (NarrowGroupedStripSpentCm.spare cap answers) answers read (requests cap gs) [] i).length≤clearCap)
      (tail : Trace entry bulk cap gs out (Fair.drop (first++last).length w) later remaining) :
      Trace entry bulk cap (g::gs) (out++archives read) w ((first++last)++later)
        (fee g.head.ctx g.head.request cap localFare g.raw work clearCap+2+remaining)

theorem reached {N : ℕ} {entry : T} {bulk : Bool} {cap : ℕ} {gs : List (Group N)}
    {out : List Cell} {w : Stream} {coins : List Bool} {paid : ℕ}
    (prior : List Cell) (trace : Trace entry bulk cap gs out w coins paid) :
    (NarrowGroupQueueCm.block entry bulk).Exec (start (requests cap gs) prior) (start [] (out++prior)) coins (paid+1) ∧
      Draw.Covers w 0 coins := by
  suffices ran : (lap entry bulk).Travel NarrowGroupQueueCm.more (start (requests cap gs) prior)
      (start [] (out++prior)) coins paid ∧ Draw.Covers w 0 coins by
    exact ⟨ran.1.exit rfl,ran.2⟩
  induction trace generalizing prior with
  | done w => exact ⟨Draw.Runs.refl _ _,trivial⟩
  | @next g gs localFare work clearCap answers read out first last later w remaining
      rational length fit covered screen cleanup tail ih =>
    obtain ⟨head,coverage⟩ := one prior (requests cap gs) clearCap (NarrowAddressRunsCm.stop cap gs)
      rational length fit covered screen (by
        intro i off
        change (workStore g (NarrowGroupedStripSpentCm.spare cap answers) answers read (requests cap gs) prior i).length≤clearCap
        rw [scratch_only g _ answers read (requests cap gs) prior i off]
        exact cleanup i off)
    have began := head.travel (i:=NarrowGroupQueueCm.more) (by
      change NarrowGroupSliceCm.stream _ _ _≠[]
      intro impossible
      cases impossible)
    obtain ⟨rest,fair⟩ := ih (archives read++prior)
    have laterFair : Draw.Covers w (0+(first++last).length) later := by
      simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fair)
    exact ⟨by simpa only [requests,NarrowGroupFramesCm.groupInput,List.append_assoc] using
      began.trans rest,Draw.covers_append.mpr ⟨coverage,laterFair⟩⟩


end NarrowGroupedStripQueueCm

#print axioms NarrowGroupedStripQueueCm.reached
