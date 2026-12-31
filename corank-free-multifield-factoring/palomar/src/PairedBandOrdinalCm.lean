/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedSubstitutionPeelCm

@[expose] public section

/-! The paired receipt order is the actual public append order. The two
atom ordinals are consecutive even when some targets are exhausted. -/
noncomputable section
namespace PairedBandOrdinalCm

open BitTape BitXCode
open BandArchiveRationalParityCm (Archive)
open CorrectedPrivateSurveyCm (Public)
open PairedBandSubstitutionCm (PairReceipt)
open PairedTargetReceiptCm (Tag)
open CompactSourceTemplateCm (Window)
open CorrectedRuntimeBandQueueCm (Job)

set_option maxRecDepth 29000
set_option maxHeartbeats 3300000

def archiveAt : Public → Option Archive
  | .archive r _ _ => some r.archive
  | .terminal .. => none

def archives (xs : List PairReceipt) : List (Option Archive) :=
  xs.flatMap fun x => [some x.source, some x.bulk]

theorem targets {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {w ws old new report tags coins work}
    (trace : PairedBandTargetQueueCm.Trace s is w ws old new report tags coins work) :
    ∃ xs : List PairReceipt, xs.map PairReceipt.tag = tags ∧
      new.map archiveAt = old.map archiveAt ++ archives xs := by
  induction trace with
  | done w old =>
    exact ⟨[], rfl, by simp [archives]⟩
  | next reached _ _ ih =>
    obtain ⟨xs, tagged, rows⟩ := ih
    cases reached with
    | hit src bulk unread q shell same matched sw bw sf bf sb bb ran =>
      let first : PairReceipt := ⟨src.archive, bulk.archive, .hit _ _ src bulk unread q shell same matched ran⟩
      refine ⟨first::xs, ?_, ?_⟩
      · exact congrArg (first.tag :: ·) tagged
      · rw [rows]
        simp only [List.map_append, List.map_cons, CorrectedArchiveFrameCm.archive_exact, List.map_nil,
          List.append_assoc, archives, List.flatMap_cons, archiveAt, List.cons_append, List.nil_append, first]
    | exhausted ran => exact ⟨xs, tagged, rows⟩

theorem bands {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {w js old final earlier labels report tags coins work}
    (trace : PairedRuntimeBandQueueCm.Trace s is w js old final earlier labels report tags coins work) :
    ∃ xs : List PairReceipt, xs.map PairReceipt.tag = tags ∧
      (earlier++final).map archiveAt = old.map archiveAt ++ archives xs := by
  induction trace with
  | done w rows => exact ⟨[], rfl, by simp [archives]⟩
  | next band _ ih =>
    obtain ⟨front, frontTags, frontRows⟩ := targets band.bandTrace
    obtain ⟨tail, tailTags, tailRows⟩ := ih
    refine ⟨front++tail, by simp only [List.map_append, frontTags, tailTags], ?_⟩
    rw [List.append_assoc, List.map_append, tailRows, frontRows]
    simp [archives, List.flatMap_append]

theorem joined {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {w ws frontier firstReport firstTags firstCoins firstWork js final earlier labels laterReport
      laterTags laterCoins laterWork}
    (first : PairedBandTargetQueueCm.Trace s is w ws [] frontier firstReport firstTags firstCoins firstWork)
    (later : PairedRuntimeBandQueueCm.Trace s is (Fair.drop firstCoins.length w) js frontier final earlier
      labels laterReport laterTags laterCoins laterWork) :
    ∃ xs ys : List PairReceipt, xs.map PairReceipt.tag = firstTags ∧ ys.map PairReceipt.tag = laterTags ∧
      (earlier++final).map archiveAt = archives (xs++ys) := by
  obtain ⟨xs, firstKeys, firstRows⟩ := targets first
  obtain ⟨ys, laterKeys, laterRows⟩ := bands later
  exact ⟨xs, ys, firstKeys, laterKeys, by rw [laterRows, firstRows]; simp [archives, List.flatMap_append]⟩

theorem occurrence (pairs : List PairReceipt) (j : ℕ) (x : PairReceipt) (atKey : pairs[j]? = some x) :
    (archives pairs)[2*j]? = some (some x.source) ∧
      (archives pairs)[2*j+1]? = some (some x.bulk) := by
  induction pairs generalizing j with
  | nil => simp at atKey
  | cons y ys ih =>
    cases j with
    | zero =>
      have eq : y=x := Option.some.inj atKey
      subst y
      exact ⟨rfl,rfl⟩
    | succ j =>
      have rest := ih j (by simpa using atKey)
      change ([some y.source, some y.bulk] ++ archives ys)[2*(j+1)]? = _ ∧
        ([some y.source, some y.bulk] ++ archives ys)[2*(j+1)+1]? = _
      rw [show 2*(j+1) = 2*j+2 by omega, show 2*j+2+1 = (2*j+1)+2 by omega]
      simpa only [List.cons_append, List.nil_append, List.getElem?_cons_succ] using rest

end PairedBandOrdinalCm

#print axioms PairedBandOrdinalCm.joined
#print axioms PairedBandOrdinalCm.occurrence
