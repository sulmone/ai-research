/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCRTMultiRulesCm
public import CofinalOddSelectedArchiveReceiptCm
public import Batteries.Tactic.OpenPrivate
import all CofinalOddSelectedArchiveReceiptCm

@[expose] public section

/-! Recover each selected bulk report from its actual radix ticket
and retain its original field, point, and rational report. -/
noncomputable section
namespace CofinalCRTActualMultiReceiptsCm

open NativeMixedLedger (Family FieldSlot slotID)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (labels)
open BulkMarkedReportBatchCm (Report)
open NarrowOddLiveCommitCm (chosen start)
open ReachedNarrowCRTGroupedReportsCm (ReportAt source_report marked_report)
open CofinalOddSelectedArchiveReceiptCm (ordered Seen)
open ReachedNarrowMultiRuleFramesCm (Multi)
open ReachedNarrowCRTRuleBookCm (Paid)
open ReachedNarrowCRTLiveSquareCm (read)
open private selected_members from CofinalOddSelectedArchiveReceiptCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8500000

private theorem ticket {rs : List Report} {src : BandShellRequestsCm.Request}
    {ys : List BitTape.Row} {xs : List Archive} (seen : ordered rs src ys xs) :
    ∀ a∈xs,∃ y,Seen rs src y a := by
  induction seen with
  | nil => simp
  | cons first rest ih =>
    intro a found
    rcases List.mem_cons.mp found with rfl|later
    · exact ⟨_,first⟩
    · exact ih a later

private theorem tag_field (src : BandShellRequestsCm.Request) {tag : BandShellRequestsCm.Label}
    (present : tag∈labels src) : tag.field=src.archive.field := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp present
  rfl

variable {N k : ℕ} [NeZero N]

theorem paid (F : Family N k) (j : FieldSlot k) (ordinal : ℕ)
    (rs : List Report) (src : BandShellRequestsCm.Request) {tickets : List BitTape.Row} {as : List Archive}
    (seen : ordered rs src tickets as)
    {R : BitYSource.Rank.Request N} (sourceReach : ReportAt R false src.archive)
    (sourceQ : R.s.Q=(F.proposal j).Q) (sourceR : R.s.r=(F.proposal j).r)
    (sourceRough : ∀ p : ℕ,p.Prime→p ≤ R.params.y→¬p∣N)
    (bulkReach : ∀ r∈rs,r.shell.archive.field=slotID j →
      ∃ S : BitYSource.Rank.Request N,ReportAt S true r.shell.archive ∧
        S.s.Q=(F.proposal j).Q ∧ S.s.r=(F.proposal j).r ∧
        (∀ p : ℕ,p.Prime→p ≤ S.params.y→¬p∣N))
    (resident : src.archive.field=slotID j)
    (unit : IsUnit ((F.proposal j).Q:ZMod N))
    (prime : src.archive.parent.Prime) (targetRough : ¬src.archive.parent∣N) :
    Paid F ((⟨src.archive,chosen src as⟩ : Multi).rule ordinal) := by
  obtain ⟨divides,sourceChecked⟩ := source_report sourceReach
  rw [sourceQ,sourceR] at divides sourceChecked
  apply NarrowOddRuleWordsCm.paid (read F) ordinal src.archive (chosen src as)
  · exact CofinalCRTMultiRulesCm.source_word F j ordinal src.archive resident src.source unit
      prime targetRough divides R.params.y sourceChecked sourceRough
  · intro a selected i
    have mem := selected_members (start src) as a selected
    obtain ⟨_,row⟩ := ticket seen a mem
    obtain ⟨e,found,wanted,exactArchive,_⟩ := row.witness
    obtain ⟨report,present,label,atReport,tag,mark⟩ :=
      ReachedNarrowBulkRuleOriginCm.ordinary_entry rs e found
    have field := (tag_field report.shell atReport).symm.trans
      ((tag_field src (tag ▸ wanted)).trans resident)
    obtain ⟨S,proof,Q,r,rough⟩ := bulkReach report present field
    have bulkChecked := marked_report proof label
    rw [Q,r] at bulkChecked
    rw [←exactArchive,mark]
    exact CofinalCRTMultiRulesCm.bulk_word F j i _ ((tag_field report.shell atReport).trans field) rfl
      unit S.params.y bulkChecked rough

end CofinalCRTActualMultiReceiptsCm

#print axioms CofinalCRTActualMultiReceiptsCm.paid
