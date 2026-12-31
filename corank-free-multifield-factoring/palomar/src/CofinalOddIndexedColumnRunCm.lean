/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalActualBookRationalOrderCm
public import CofinalMultiRuleColumnWeightCm
import all CofinalTypedTerminalAtomCm
import all RelaxedTerminalReaderCm

@[expose] public section

/-! The actual source-first history defines the exact archive slot used
by each emitted rule atom. Join those slots to the verified odd attachments. -/
noncomputable section
namespace CofinalOddIndexedColumnRunCm

open BitTape
open BandArchiveRationalParityCm (Archive)
open MixedExpandedFlagsCm (Resident)
open CofinalTypedTerminalAtomCm (Corrected)
open NarrowOddShellParityCm (odd)
open NarrowOddSignedRuleCm (Part)
open FifthSourceIncidence (pointSlope)
open ReachedNarrowMultiRuleFramesCm (Multi count)
open CofinalMultiRuleColumnWeightCm (Located LocatedBulk Reached Run)
open PairedBandOrdinalCm (archiveAt)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 9100000
set_option synthInstance.maxSize 177000

abbrev Request := CorrectedArchiveFrameCm.Request

structure Match (cutoff : ℕ) (source bulk : Archive) : Prop where
  mode : bulk.bulk=true
  field : bulk.field=source.field
  slope : pointSlope bulk.parent bulk.point=pointSlope bulk.parent source.point
  lower : ∀ pe∈bulk.algebraic.factors,pe.1 ≤ cutoff

structure Raw (cutoff : ℕ) (m : Multi) : Prop where
  source : m.source.bulk=false
  attachments : ∀ a∈m.bulk,Match cutoff m.source a
  once : (m.bulk.map Archive.parent).Nodup
  chosen : (m.bulk.map Archive.parent).toFinset=odd cutoff m.source

def Access (r : Resident) (i : ℕ) (as : List Archive) : Prop :=
  ∀ j a,as[j]?=some a → ∃ req : Request,req.archive=a ∧ Located r (i+j) req

private theorem get_prefix {A : Type} (xs ys : List A) (j : ℕ) (a : A) (h : xs[j]?=some a) :
    (xs++ys)[j]?=some a := by
  induction xs generalizing j with
  | nil => cases j <;> cases h
  | cons x xs ih =>
    cases j with
    | zero => exact h
    | succ j => exact ih j h

private theorem get_suffix {A : Type} (xs ys : List A) (j : ℕ) :
    (xs++ys)[xs.length+j]?=ys[j]? := by
  induction xs with
  | nil => simp only [List.nil_append,List.length_nil,Nat.zero_add]
  | cons a tail ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.getElem?_cons_succ] using ih

theorem front {r : Resident} {i : ℕ} {as bs : List Archive}
    (h : Access r i (as++bs)) : Access r i as :=
  fun j a found=>h j a (get_prefix as bs j a found)

private theorem back {r : Resident} {i : ℕ} {as bs : List Archive}
    (h : Access r i (as++bs)) : Access r (i+as.length) bs := by
  intro j a found
  have rhs := get_suffix as bs j
  rw [found] at rhs
  simpa only [Nat.add_assoc] using h (as.length+j) a rhs

private theorem front_head {r : Resident} {i : ℕ} {a : Archive} {as : List Archive}
    (h : Access r i (a::as)) : ∃ req : Request,req.archive=a ∧ Located r i req := by
  simpa only [Nat.add_zero] using h 0 a rfl

private theorem front_tail {r : Resident} {i : ℕ} {a : Archive} {as : List Archive}
    (h : Access r i (a::as)) : Access r (i+1) as := by
  intro j a read
  have addr : i+1+j=i+(j+1) := by omega
  rw [addr]
  exact h (j+1) a read

theorem actual_access (r : Resident) (ms : List Multi) (correct : Corrected r)
    (order : r.archive.map archiveAt=(ms.flatMap Multi.archives).map some)
    (stop : r.wideBase=r.base+(ms.flatMap Multi.archives).length)
    (typed : ∀ a∈ms.flatMap Multi.archives,2 ≤ a.field) :
    Access r r.base (ms.flatMap Multi.archives) := by
  intro j a arrived
  have atIndex := congrArg (fun xs : List (Option Archive)=>xs[j]?) order
  rw [List.getElem?_map,List.getElem?_map,arrived] at atIndex
  cases cell : r.archive[j]? with
  | none =>
    rw [cell] at atIndex
    cases atIndex
  | some row =>
    rw [cell] at atIndex
    cases row with
    | terminal req bound fit => cases atIndex
    | archive req bound fit =>
      have content : req.archive=a := Option.some.inj (Option.some.inj atIndex)
      obtain ⟨g,exactReq⟩ := correct j req bound fit cell
      subst req
      have exactArchive : g.archive=a := content
      have index : j<(ms.flatMap Multi.archives).length := (List.getElem?_eq_some_iff.mp arrived).1
      have fitField : 2 ≤ g.archive.field := exactArchive.symm ▸ typed a (List.mem_iff_getElem?.mpr ⟨j,arrived⟩)
      have place : r.base+j-r.base=j := by omega
      have found : r.archive[r.base+j-r.base]?=some (.archive (CorrectedArchiveFrameCm.request g) bound fit) := by
        rw [place]
        exact cell
      exact ⟨g,exactArchive,fitField,⟨bound,fit,found⟩,by omega,by omega⟩

private theorem mount_bulk {r : Resident} {cutoff i : ℕ} {src : Request} {xs : List Archive}
    (access : Access r i xs) (matchAll : ∀ a∈xs,Match cutoff src.archive a) :
    ∃ parts : List (Part cutoff src),LocatedBulk r cutoff src i xs parts ∧
      parts.map Part.prime=xs.map Archive.parent := by
  induction xs generalizing i with
  | nil => exact ⟨[],.nil i,rfl⟩
  | cons a xs ih =>
    obtain ⟨req,wire,place⟩ := front_head access
    have exactHit := matchAll a List.mem_cons_self
    obtain ⟨parts,tail,parents⟩ := ih (front_tail access)
      (fun b h=>matchAll b (List.mem_cons_of_mem _ h))
    let hd : Part cutoff src := {
      prime := a.parent
      request := req
      ordinal := i
      exponent := 1
      field := by rw [wire]; exact exactHit.field
      mode := by rw [wire]; exact exactHit.mode
      parent := by rw [wire]
      slope := by rw [wire]; exact exactHit.slope
      bounded := by rw [wire]; exact exactHit.lower }
    have atHead : LocatedBulk r cutoff src i (req.archive::xs) (hd::parts) :=
      .cons (b:=hd) place rfl rfl tail
    rw [wire] at atHead
    exact ⟨hd::parts,atHead,by simp only [List.map_cons,hd,parents]⟩

theorem certify {r : Resident} {cutoff i : ℕ} {m : Multi}
    (access : Access r i m.archives) (shell : Raw cutoff m) : Nonempty (Reached r cutoff i m) := by
  obtain ⟨src,wire,atSource⟩ := front_head access
  obtain ⟨parts,tail,parents⟩ := mount_bulk (src:=src) (cutoff:=cutoff) (front_tail access) (by
    intro a h
    rw [wire]
    exact shell.attachments a h)
  exact ⟨⟨src,wire,wire.symm ▸ shell.source,atSource,parts,tail,parents.symm ▸ shell.once,
    by rw [parents,wire]; exact shell.chosen⟩⟩

theorem run {r : Resident} {cutoff i : ℕ} {ms : List Multi}
    (access : Access r i (ms.flatMap Multi.archives)) (shells : ∀ m∈ms,Raw cutoff m) :
    Run r cutoff i ms := by
  induction ms generalizing i with
  | nil => exact .nil i
  | cons m tail ih =>
    obtain ⟨head⟩ := certify (front access) (shells m List.mem_cons_self)
    exact .cons head (ih (back access) (fun m h=>shells m (List.mem_cons_of_mem _ h)))

theorem reached {N base high cutoff : ℕ} {main : List (CappedPrivateDescendantDemandCm.Record N)}
    {first later : List Multi} {out : Store NarrowOddHistoryTwoPassCm.Tape Cell}
    (history : CofinalOddTwoPassRationalReceiptCm.Finished main base high first later out)
    (r : Resident) (correct : Corrected r)
    (residentArchive : ∃ past front,
      r.archive=past++front ∧
      out (.inl (.inl HistoryDemandLiveInputCm.oldLedger))=(CorrectedArchiveLedgerAppendCm.stream past).reverse ∧
      out (.inl (.inl HistoryDemandLiveInputCm.liveLedger))=(CorrectedArchiveLedgerAppendCm.stream front).reverse ∧
      (past++front).map archiveAt=CofinalOddTwoPassRationalReceiptCm.views (first++later))
    (stop : r.wideBase=r.base+((first++later).flatMap Multi.archives).length)
    (typed : ∀ a∈(first++later).flatMap Multi.archives,2 ≤ a.field)
    (shells : ∀ m∈first++later,Raw cutoff m) :
    Run r cutoff r.base (first++later) ∧
      out NarrowFirstResultHandoffCm.firstAt=(ReachedNarrowMultiRuleFramesCm.certificates first).reverse ∧
      out NarrowHistoryTwoPassCm.laterAt=(ReachedNarrowMultiRuleFramesCm.certificates later).reverse := by
  obtain ⟨past,front,wire,_,_,indexed⟩ := residentArchive
  have shapes := congrArg (fun xs=>xs.map archiveAt) wire
  have input : r.archive.map archiveAt=(((first++later).flatMap Multi.archives).map some) :=
    shapes.trans indexed
  exact ⟨run (actual_access r (first++later) correct input stop typed) shells,history.firstLog,history.laterLog⟩

end CofinalOddIndexedColumnRunCm

#print axioms CofinalOddIndexedColumnRunCm.actual_access
#print axioms CofinalOddIndexedColumnRunCm.reached
